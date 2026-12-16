import GaloisForLFunctions.goldbach.CircleMethod.GoldbachExceptionalSetEngine
import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingCharacterPrimes
import GaloisForLFunctions.RHTower.Sieve.SquarefreeTotientLogMean

/-!
# Polynomial Major-Arc `L²` Energy Share `η`, Irreducible `(1 - η)` Minor-Arc Share, and Farey Parseval Obstruction

Quantifying the `L²` energy distribution of the dyadic log-weighted prime exponential sum
`dyadicPrimeGridSum (5 * N) N r` across polynomial Farey major-arc unions
`polyMajorArcGrid η ω N = ⋃_{(q, a) ∈ fareyCenters ⌊N^η⌋₊} {r < 5 N : |circOffset (5N) q a r| ≤ N^ω / N}`:

1. **Exact shift-invariant tent & prime discrete Parseval identities and Stage-2 log-squared mean**
   (`sum_norm_sq_dyadicIntervalGridSum_eq`, `sum_norm_sq_dyadicPrimeGridSum`,
   `tendsto_sum_dyadicPrimeLogSq_div`):
   for `2 N < R` and every `α₀ ∈ ℝ`, `∑_{r < R} ‖I_N(r/R - α₀)‖² = R * N` and
   `∑_{r < R} ‖S_{(N, 2N]}(r)‖² = R * ∑_{N < p ≤ 2N} (log p)²`, with unconditional Stage-2 limit
   `(∑_{N < p ≤ 2N} (log p)²) / (N log N) → 1`.

2. **Exact Ramanujan-tent model `L²` bound and asymptotic share `η` for all `η, ω > 0`**
   (`ramanujanModel_l2_le_mul_sqfreeTotientInv`, `tendsto_ramanujanModel_l2_share_eq_eta`):
   without any zero-free hypothesis, the normalized Ramanujan-tent model `L²` energy up to
   denominator `Q` is at most `N * ∑_{1 ≤ q ≤ Q} sqfreeTotientInv q`, and at `Q = ⌊N^η⌋₊` converges
   after division by `N log N` to `η` (strictly `< 1 / 2` across the entire Farey-disjointness
   regime `η < 1 / 2`).

3. **Unconditional polynomial major/minor `L²` energy split and single-target Parseval obstruction**
   (`tendsto_polyMajorArcGrid_l2_share_unconditional`, `tendsto_majorArcGrid_l2_share`,
   `tendsto_minorArcGrid_l2_share`, `eventually_polyMajorArcGrid_minorArc_l2_obstruction`,
   `eventually_majorArcGrid_minorArc_l2_obstruction`):
   unconditionally whenever `0 < η`, `0 < ω`, and `3 η + 2 ω < 1 / 50` (including
   `(η, ω) = (1 / 3000, 1 / 1000)` on `majorArcGrid N`), `polyMajorArcGrid η ω N` carries exact
   asymptotic `L²` share `η` (`1 / 3000` on `majorArcGrid N`), the minor arcs carry exact share
   `1 - η` (`2999 / 3000`), and single-target minor-arc `L²` domination fails at every target `M`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex Filter ArithmeticFunction
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.Goldbach.MajorArcs
open RHTower.Sieve
open scoped BigOperators Classical Topology

noncomputable section
set_option autoImplicit false

/-! ## §1. Shift-Invariant Tent & Dyadic Prime Parseval Laws and Stage-2 Log-Squared Asymptotic -/

/-- **Shift-invariant discrete tent `L²` Parseval identity:** for every `2 N < R` and every real
shift `α₀ ∈ ℝ`, `∑_{r < R} ‖I_N(r / R - α₀)‖² = R * N`. -/
theorem sum_norm_sq_dyadicIntervalGridSum_eq {R N : ℕ} (hRN : 2 * N < R) (α₀ : ℝ) :
    ∑ r ∈ range R, ‖dyadicIntervalGridSum N ((r : ℝ) / R - α₀)‖ ^ 2 = (R : ℝ) * (N : ℝ) := by
  have hR0 : 0 < R := by omega
  have h2N1 : 2 * N + 1 ≤ R := by omega
  let c : ℕ → ℂ := fun s => if N < s then ex (-(s : ℝ) * α₀) else 0
  have hset : Ioc N (2 * N) = (range (2 * N + 1)).filter (fun s => N < s) := by
    ext s
    simp only [mem_Ioc, mem_filter, mem_range]
    omega
  have hrew : ∀ r : ℕ,
      dyadicIntervalGridSum N ((r : ℝ) / R - α₀) =
        ∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * r / R) := by
    intro r
    unfold dyadicIntervalGridSum
    rw [hset, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [c]
    split_ifs with hs
    · rw [← ex_add]
      congr 1
      ring
    · simp
  have hpars := sum_normSq_eq hR0 h2N1 c
  have hlhs :
      ∑ r ∈ range R, ‖dyadicIntervalGridSum N ((r : ℝ) / R - α₀)‖ ^ 2 =
        ∑ r ∈ range R, Complex.normSq (∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * r / R)) :=
    sum_congr rfl fun r _ => by rw [hrew r, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ s ∈ range (2 * N + 1), Complex.normSq (c s) = (N : ℝ) := by
    have heq :
        ∑ s ∈ range (2 * N + 1), Complex.normSq (c s) = ∑ _s ∈ Ioc N (2 * N), (1 : ℝ) := by
      rw [hset, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      dsimp only [c]
      split_ifs with hs
      · rw [Complex.normSq_eq_norm_sq, norm_ex, one_pow]
      · exact Complex.normSq_zero
    rw [heq, sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul, mul_one]
  rw [hlhs, hpars, hrhs]

private lemma sum_dyadicPrimeLog_eq_theta_sub (N : ℕ) :
    ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p =
      Chebyshev.theta ((2 * N : ℕ) : ℝ) - Chebyshev.theta (N : ℝ) := by
  have htheta : ∀ k : ℕ,
      Chebyshev.theta (k : ℝ) = ∑ n ∈ Icc 0 k, if n.Prime then Real.log n else 0 := by
    intro k
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, sum_filter]
  rw [htheta (2 * N), htheta N,
    ← add_sum_Ioc_eq_sum_Icc (f := fun n : ℕ => if n.Prime then Real.log n else 0)
      (by omega : N ≤ 2 * N),
    add_sub_cancel_left, sum_filter]

private lemma tendsto_chebyshevTheta_div_real :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hzero : Tendsto (fun x : ℝ => |Chebyshev.theta x - x| / x) atTop (𝓝 0) := by
    let Cθ : ℝ := 802 * (RHTower.xiLineTwoLogDerivConstant + 2)
    have hCθ_nn : 0 ≤ Cθ :=
      mul_nonneg (by norm_num) (add_nonneg RHTower.xiLineTwoLogDerivConstant_nonneg zero_le_two)
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 160000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have hdecay : Tendsto (fun x : ℝ => Cθ * x ^ (-(20011 / 160000 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := Cθ)).mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 20011 / 160000))
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun x hx =>
        div_nonneg (abs_nonneg _) (lt_of_lt_of_le zero_lt_one hx).le⟩) ?_ hdecay
    filter_upwards [eventually_ge_atTop (4294967296 : ℝ), h_o] with x hx hlog
    have hx_pos : 0 < x := by linarith only [hx]
    have hx1 : 1 ≤ x := by linarith only [hx]
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hlog
    have hlog_sq : Real.log x ^ 2 ≤ x ^ (2 / 160000 : ℝ) := by
      calc
        Real.log x ^ 2 ≤ (x ^ (1 / 160000 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hl0 hlog 2
        _ = x ^ (2 / 160000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hst := abs_chebyshevTheta_sub_le_stage2 hx
    change |Chebyshev.theta x - x| ≤ Cθ * x ^ stage2Exponent * Real.log x ^ 2 at hst
    have hnum : |Chebyshev.theta x - x| ≤ Cθ * x ^ (139989 / 160000 : ℝ) := by
      calc
        |Chebyshev.theta x - x|
          ≤ Cθ * x ^ stage2Exponent * x ^ (2 / 160000 : ℝ) :=
            hst.trans (mul_le_mul_of_nonneg_left hlog_sq
              (mul_nonneg hCθ_nn (Real.rpow_nonneg hx_pos.le _)))
        _ = Cθ * (x ^ (139987 / 160000 : ℝ) * x ^ (2 / 160000 : ℝ)) := by
            unfold stage2Exponent; ring
        _ = Cθ * x ^ (139989 / 160000 : ℝ) := by
            rw [← Real.rpow_add hx_pos]; congr 2; norm_num
    calc
      |Chebyshev.theta x - x| / x
        ≤ (Cθ * x ^ (139989 / 160000 : ℝ)) / x ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hnum hx_pos.le
      _ = Cθ * (x ^ (139989 / 160000 : ℝ) / x ^ (1 : ℝ)) := mul_div_assoc _ _ _
      _ = Cθ * x ^ (-(20011 / 160000 : ℝ)) := by
          rw [← Real.rpow_sub hx_pos]; congr 2; norm_num
  have hsub : Tendsto (fun x : ℝ => Chebyshev.theta x / x - 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine hzero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx]
  simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))

private lemma tendsto_dyadicTheta_div_nat :
    Tendsto (fun N : ℕ =>
      (Chebyshev.theta ((2 * N : ℕ) : ℝ) - Chebyshev.theta (N : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
  have ht1 : Tendsto (fun N : ℕ => Chebyshev.theta (N : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    tendsto_chebyshevTheta_div_real.comp tendsto_natCast_atTop_atTop
  have ht2_arg : Tendsto (fun N : ℕ => (2 : ℝ) * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
  have ht2_base :
      Tendsto (fun N : ℕ => 2 * (Chebyshev.theta (2 * (N : ℝ)) / (2 * (N : ℝ)))) atTop
        (𝓝 (2 * (1 : ℝ))) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_chebyshevTheta_div_real.comp ht2_arg)
  have ht2 : Tendsto (fun N : ℕ => Chebyshev.theta ((2 * N : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 2) := by
    have h2 : (2 : ℝ) * 1 = 2 := by norm_num
    rw [h2] at ht2_base
    refine ht2_base.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp [hNr]
  have hdiff := ht2.sub ht1
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h21] at hdiff
  exact hdiff.congr (fun N => (sub_div _ _ _).symm)

/-- **Unconditional Stage-2 dyadic prime log-squared asymptotic:**
`(∑_{N < p ≤ 2N, p prime} (log p)²) / (N log N) → 1` as `N → ∞`. -/
theorem tendsto_sum_dyadicPrimeLogSq_div :
    Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) /
          ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 1) := by
  have hlow :
      Tendsto (fun N : ℕ =>
        (Chebyshev.theta ((2 * N : ℕ) : ℝ) - Chebyshev.theta (N : ℝ)) / (N : ℝ)) atTop (𝓝 1) :=
    tendsto_dyadicTheta_div_nat
  have hlog_inv : Tendsto (fun N : ℕ => Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hhigh :
      Tendsto (fun N : ℕ =>
        (1 + Real.log 2 / Real.log (N : ℝ)) *
          ((Chebyshev.theta ((2 * N : ℕ) : ℝ) - Chebyshev.theta (N : ℝ)) / (N : ℝ)))
        atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hlog_inv).mul hlow
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hsum_ge :
        Real.log (N : ℝ) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ≤
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hpN : (N : ℝ) ≤ p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      have hlp : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hNr hpN
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlp (hlogN_pos.le.trans hlp)
    rw [← sum_dyadicPrimeLog_eq_theta_sub]
    calc
      (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) / (N : ℝ)
        = (Real.log (N : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) /
            ((N : ℝ) * Real.log (N : ℝ)) := by
          field_simp [hNr.ne', hlogN_pos.ne']
      _ ≤ (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) /
            ((N : ℝ) * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right hsum_ge (mul_pos hNr hlogN_pos).le
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hsum_le :
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 ≤
          (Real.log (N : ℝ) + Real.log 2) *
            ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hp2N : (p : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hlp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
      have hlp : Real.log (p : ℝ) ≤ Real.log (N : ℝ) + Real.log 2 := by
        have h := Real.log_le_log hp_pos hp2N
        rwa [Real.log_mul two_ne_zero hNr.ne', add_comm] at h
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlp hlp_nn
    rw [← sum_dyadicPrimeLog_eq_theta_sub]
    calc
      (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) / ((N : ℝ) * Real.log (N : ℝ))
        ≤ ((Real.log (N : ℝ) + Real.log 2) *
            ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) /
            ((N : ℝ) * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right hsum_le (mul_pos hNr hlogN_pos).le
      _ = (1 + Real.log 2 / Real.log (N : ℝ)) *
            ((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) / (N : ℝ)) := by
          field_simp [hNr.ne', hlogN_pos.ne']

/-! ## §2. General Polynomial Major-Arc Family and Exact Ramanujan-Tent `L²` Energy Share `η` -/

/-- General polynomial inner major arc of half-width `N^ω / N` around reduced Farey center
`(q, a)` on `range (5 * N)`. -/
def polyInnerArc (ω : ℝ) (N q a : ℕ) : Finset ℕ :=
  (range (5 * N)).filter (fun r : ℕ =>
    |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ ω / (N : ℝ))

/-- Union of polynomial inner major arcs over all reduced Farey centers `(q, a)` of denominator
`1 ≤ q ≤ ⌊N^η⌋₊`. -/
def polyMajorArcGrid (η ω : ℝ) (N : ℕ) : Finset ℕ :=
  (fareyCenters ⌊(N : ℝ) ^ η⌋₊).biUnion (fun qa => polyInnerArc ω N qa.1 qa.2)

theorem polyMajorArcGrid_subset (η ω : ℝ) (N : ℕ) :
    polyMajorArcGrid η ω N ⊆ range (5 * N) := by
  intro r hr
  rcases mem_biUnion.mp hr with ⟨qa, _, hqa⟩
  exact (mem_filter.mp hqa).1

theorem polyInnerArc_stage2_eq (N q a : ℕ) :
    polyInnerArc (1 / 1000 : ℝ) N q a = innerMajorArc N q a := rfl

theorem polyMajorArcGrid_stage2_eq (N : ℕ) :
    polyMajorArcGrid (1 / 3000 : ℝ) (1 / 1000 : ℝ) N = majorArcGrid N := rfl

/-- Normalized Ramanujan-tent `L²` model energy across all Farey centers of denominator `≤ Q`. -/
def ramanujanModelL2 (Q : ℕ) (ω : ℝ) (N : ℕ) : ℝ :=
  (1 / ((5 * N : ℕ) : ℝ)) *
    ∑ qa ∈ fareyCenters Q,
      ∑ r ∈ polyInnerArc ω N qa.1 qa.2,
        ‖(((moebius qa.1 : ℤ) : ℂ) / (qa.1.totient : ℂ)) *
          dyadicIntervalGridSum N (circOffset (5 * N) qa.1 qa.2 r)‖ ^ 2

private lemma sum_fareyCenters_real_eq_sum_Icc (Q : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ qa ∈ fareyCenters Q, F qa =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q), F (q, a) := by
  rw [← Finset.sum_sigma (s := Icc 1 Q) (t := fun q => (range q).filter (·.Coprime q))
    (f := fun x => F (x.1, x.2))]
  refine sum_bij (fun qa _ => ⟨qa.1, qa.2⟩) ?_ ?_ ?_ ?_
  · intro qa hqa
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range, mem_sigma] at hqa ⊢
    exact ⟨hqa.1.1, hqa.2.1, hqa.2.2⟩
  · intro qa₁ _ qa₂ _ h
    cases qa₁; cases qa₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro s hs
    simp only [mem_sigma, mem_Icc, mem_filter, mem_range] at hs
    refine ⟨(s.1, s.2), ?_, rfl⟩
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨hs.1, lt_of_lt_of_le hs.2.1 (hs.1.2.trans (Nat.le_succ Q))⟩, hs.2.1, hs.2.2⟩
  · intro _ _; rfl

private lemma totient_mul_moebius_sq_div_totient_sq {q : ℕ} (hq : 1 ≤ q) :
    (q.totient : ℝ) * (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) =
      sqfreeTotientInv q := by
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [sqfreeTotientInv_apply]
  by_cases hsq : Squarefree q
  · rw [if_pos hsq]
    have hmu : ((moebius q : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hsq
    rw [hmu]
    field_simp [htot_pos.ne']
  · rw [if_neg hsq, moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- **Universal finite-`N` upper bound on the Ramanujan-tent model `L²` energy:** for every
`N ≥ 1`, `Q : ℕ`, and `ω : ℝ` (with no zero-free assumption),
`ramanujanModelL2 Q ω N ≤ N * ∑_{1 ≤ q ≤ Q} sqfreeTotientInv q`. -/
theorem ramanujanModel_l2_le_mul_sqfreeTotientInv {N : ℕ} (hN : 1 ≤ N) (Q : ℕ) (ω : ℝ) :
    ramanujanModelL2 Q ω N ≤ (N : ℝ) * ∑ q ∈ Icc 1 Q, sqfreeTotientInv q := by
  have h2NR : 2 * N < 5 * N := by omega
  have h5N_pos : (0 : ℝ) < ((5 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 5 * N by omega)
  unfold ramanujanModelL2
  rw [sum_fareyCenters_real_eq_sum_Icc, mul_sum, mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  rw [mul_sum]
  have ha_le : ∀ a ∈ (range q).filter (·.Coprime q),
      (1 / ((5 * N : ℕ) : ℝ)) *
          ∑ r ∈ polyInnerArc ω N q a,
            ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 ≤
        (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * (N : ℝ) := by
    intro a _
    have hpt : ∀ r : ℕ,
        ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 =
          (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
            ‖dyadicIntervalGridSum N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)‖ ^ 2 := by
      intro r
      rw [dyadicIntervalGridSum_circOffset, norm_mul, mul_pow, norm_div, Complex.norm_intCast,
        Complex.norm_natCast, div_pow, sq_abs]
    simp_rw [hpt, ← mul_sum]
    have harc_le :
        ∑ r ∈ polyInnerArc ω N q a,
            ‖dyadicIntervalGridSum N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)‖ ^ 2 ≤
          ((5 * N : ℕ) : ℝ) * (N : ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans_eq ?_
      exact sum_norm_sq_dyadicIntervalGridSum_eq h2NR ((a : ℝ) / q)
    calc
      (1 / ((5 * N : ℕ) : ℝ)) *
          ((((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
            ∑ r ∈ polyInnerArc ω N q a,
              ‖dyadicIntervalGridSum N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)‖ ^ 2)
        ≤ (1 / ((5 * N : ℕ) : ℝ)) *
            ((((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
              (((5 * N : ℕ) : ℝ) * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left harc_le (by positivity)) (by positivity)
      _ = (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * (N : ℝ) := by
          field_simp [h5N_pos.ne']
  have hcard_cop : ((range q).filter (·.Coprime q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, Nat.coprime_comm]
  refine (sum_le_sum ha_le).trans_eq ?_
  rw [sum_const, hcard_cop, nsmul_eq_mul, ← mul_assoc,
    totient_mul_moebius_sq_div_totient_sq hq1, mul_comm]

private lemma ramanujanModel_l2_ge_mul_sqfreeTotientInv {N : ℕ} (hN : 1 ≤ N) (Q : ℕ)
    {ω : ℝ} (hω : 0 ≤ ω) :
    ((N : ℝ) - (N : ℝ) / (N : ℝ) ^ ω) * (∑ q ∈ Icc 1 Q, sqfreeTotientInv q) ≤
      ramanujanModelL2 Q ω N := by
  have h2NR : 2 * N < 5 * N := by omega
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hW1 : (1 : ℝ) ≤ (N : ℝ) ^ ω := Real.one_le_rpow hNr1 hω
  have h5N_pos : (0 : ℝ) < ((5 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 5 * N by omega)
  unfold ramanujanModelL2
  rw [sum_fareyCenters_real_eq_sum_Icc, mul_sum, mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  rw [mul_sum]
  have ha_ge : ∀ a ∈ (range q).filter (·.Coprime q),
      (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
          ((N : ℝ) - (N : ℝ) / (N : ℝ) ^ ω) ≤
        (1 / ((5 * N : ℕ) : ℝ)) *
          ∑ r ∈ polyInnerArc ω N q a,
            ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
              dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 := by
    intro a _
    have hpt : ∀ r : ℕ,
        ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 =
          (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
            ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 := by
      intro r
      rw [norm_mul, mul_pow, norm_div, Complex.norm_intCast,
        Complex.norm_natCast, div_pow, sq_abs]
    simp_rw [hpt, ← mul_sum]
    have hfull :
        (1 / ((5 * N : ℕ) : ℝ)) *
            ∑ r ∈ range (5 * N), ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 =
          (N : ℝ) := by
      simp_rw [dyadicIntervalGridSum_circOffset]
      rw [sum_norm_sq_dyadicIntervalGridSum_eq h2NR ((a : ℝ) / q)]
      field_simp [h5N_pos.ne']
    have hpart := sum_filter_add_sum_filter_not (range (5 * N))
      (fun r : ℕ => |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ ω / (N : ℝ))
      (fun r => ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2)
    have hnot :
        (range (5 * N)).filter
            (fun r : ℕ => ¬ |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ ω / (N : ℝ)) =
          (range (5 * N)).filter
            (fun r : ℕ => (N : ℝ) ^ ω / (N : ℝ) <
              |fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)|) := by
      ext r; simp only [mem_filter, not_le, circOffset]
    rw [hnot] at hpart
    have htail := sum_tail_dyadicIntervalGridSum_sq_le (rfl : 5 * N = 5 * N) hN hW1 ((a : ℝ) / q)
    have harc_ge :
        (N : ℝ) - (N : ℝ) / (N : ℝ) ^ ω ≤
          (1 / ((5 * N : ℕ) : ℝ)) *
            ∑ r ∈ polyInnerArc ω N q a,
              ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 := by
      unfold polyInnerArc
      have hsplit_mul :
          (1 / ((5 * N : ℕ) : ℝ)) *
              ∑ r ∈ (range (5 * N)).filter
                  (fun r : ℕ => |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ ω / (N : ℝ)),
                ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 +
            (1 / ((5 * N : ℕ) : ℝ)) *
              ∑ r ∈ (range (5 * N)).filter
                  (fun r : ℕ => (N : ℝ) ^ ω / (N : ℝ) <
                    |fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)|),
                ‖dyadicIntervalGridSum N
                  (fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q))‖ ^ 2 =
            (N : ℝ) := by
        rw [← hfull, ← mul_add]
        congr 1
      linarith only [hsplit_mul, htail]
    calc
      (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * ((N : ℝ) - (N : ℝ) / (N : ℝ) ^ ω)
        ≤ (((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
            ((1 / ((5 * N : ℕ) : ℝ)) *
              ∑ r ∈ polyInnerArc ω N q a,
                ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left harc_ge (by positivity)
      _ = (1 / ((5 * N : ℕ) : ℝ)) *
            ((((moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
              ∑ r ∈ polyInnerArc ω N q a,
                ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2) := by ring
  have hcard_cop : ((range q).filter (·.Coprime q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, Nat.coprime_comm]
  have hsum_ge := sum_le_sum ha_ge
  rw [sum_const, hcard_cop, nsmul_eq_mul, ← mul_assoc,
    totient_mul_moebius_sq_div_totient_sq hq1, mul_comm] at hsum_ge
  exact hsum_ge

private lemma tendsto_log_floor_rpow_div_log {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => Real.log (⌊(N : ℝ) ^ η⌋₊ : ℝ) / Real.log (N : ℝ)) atTop (𝓝 η) := by
  have ht_rpow : Tendsto (fun N : ℕ => (N : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun N : ℕ => Real.log (1 / 2 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlow : Tendsto (fun N : ℕ => η + Real.log (1 / 2 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 η) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := η)).add hinv_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (tendsto_const_nhds (x := η)) ?_ ?_
  · filter_upwards [ht_rpow.eventually_ge_atTop 2, eventually_ge_atTop 2] with N h2 hN2
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hhalf_le : (1 / 2 : ℝ) * (N : ℝ) ^ η ≤ (⌊(N : ℝ) ^ η⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ η)
      linarith only [hlt, h2]
    have hlog_ge : Real.log (1 / 2 : ℝ) + η * Real.log (N : ℝ) ≤
        Real.log (⌊(N : ℝ) ^ η⌋₊ : ℝ) := by
      have hpos : 0 < (1 / 2 : ℝ) * (N : ℝ) ^ η :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos hNr η)
      have hl := Real.log_le_log hpos hhalf_le
      rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hNr η).ne',
        Real.log_rpow hNr η] at hl
    calc
      η + Real.log (1 / 2 : ℝ) / Real.log (N : ℝ)
        = (Real.log (1 / 2 : ℝ) + η * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hlogN_pos.ne', add_comm]
      _ ≤ Real.log (⌊(N : ℝ) ^ η⌋₊ : ℝ) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hlog_ge hlogN_pos.le
  · filter_upwards [ht_rpow.eventually_ge_atTop 2, eventually_ge_atTop 2] with N h2 hN2
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hQ_pos : (0 : ℝ) < (⌊(N : ℝ) ^ η⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ η)
      linarith only [hlt, h2]
    have hQ_le : (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≤ (N : ℝ) ^ η :=
      Nat.floor_le (Real.rpow_nonneg hNr.le η)
    have hlog_le : Real.log (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≤ η * Real.log (N : ℝ) :=
      (Real.log_le_log hQ_pos hQ_le).trans_eq (Real.log_rpow hNr η)
    exact (div_le_iff₀ hlogN_pos).mpr hlog_le

private lemma tendsto_floor_rpow_atTop {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ η⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (b : ℝ))
  exact ⟨N₀, fun N hN => Nat.le_floor (hN₀ N hN)⟩

private lemma tendsto_sum_sqfreeTotientInv_floor_div_log {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ =>
      (∑ q ∈ Icc 1 ⌊(N : ℝ) ^ η⌋₊, sqfreeTotientInv q) / Real.log (N : ℝ)) atTop (𝓝 η) := by
  have h1 :
      Tendsto (fun N : ℕ =>
        (∑ q ∈ Icc 1 ⌊(N : ℝ) ^ η⌋₊, sqfreeTotientInv q) /
          Real.log (⌊(N : ℝ) ^ η⌋₊ : ℝ)) atTop (𝓝 1) :=
    tendsto_sum_sqfreeTotientInv_div_log_one.comp (tendsto_floor_rpow_atTop hη)
  have h2 := tendsto_log_floor_rpow_div_log hη
  have hprod := h1.mul h2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [(tendsto_floor_rpow_atTop hη).eventually_ge_atTop 2] with N hQ2
  have hlogQ_ne : Real.log (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊(N : ℝ) ^ η⌋₊ by omega))).ne'
  field_simp [hlogQ_ne]

/-- **Exact asymptotic `L²` energy share `η` of the Ramanujan-tent model** for all `η, ω > 0`
(valid unconditionally for the model itself, including across the entire Farey-disjointness regime
`0 < η < 1 / 2`). -/
theorem tendsto_ramanujanModel_l2_share_eq_eta {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) :
    Tendsto (fun N : ℕ =>
      ramanujanModelL2 ⌊(N : ℝ) ^ η⌋₊ ω N / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 η) := by
  have hup := tendsto_sum_sqfreeTotientInv_floor_div_log hη
  have hω_decay : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ω)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hω).comp tendsto_natCast_atTop_atTop
  have hlow :
      Tendsto (fun N : ℕ =>
        (1 - (N : ℝ) ^ (-ω)) *
          ((∑ q ∈ Icc 1 ⌊(N : ℝ) ^ η⌋₊, sqfreeTotientInv q) / Real.log (N : ℝ)))
        atTop (𝓝 η) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hω_decay).mul hup
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN1 : 1 ≤ N := by omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hge := ramanujanModel_l2_ge_mul_sqfreeTotientInv hN1 ⌊(N : ℝ) ^ η⌋₊ hω.le
    calc
      (1 - (N : ℝ) ^ (-ω)) *
          ((∑ q ∈ Icc 1 ⌊(N : ℝ) ^ η⌋₊, sqfreeTotientInv q) / Real.log (N : ℝ))
        = (((N : ℝ) - (N : ℝ) / (N : ℝ) ^ ω) *
            ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ η⌋₊, sqfreeTotientInv q) /
            ((N : ℝ) * Real.log (N : ℝ)) := by
          rw [Real.rpow_neg hNr.le]
          field_simp [hNr.ne', hlogN_pos.ne', (Real.rpow_pos_of_pos hNr ω).ne']
      _ ≤ ramanujanModelL2 ⌊(N : ℝ) ^ η⌋₊ ω N / ((N : ℝ) * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right hge (mul_pos hNr hlogN_pos).le
  · filter_upwards [eventually_ge_atTop 2] with N hN2
    have hN1 : 1 ≤ N := by omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hle := ramanujanModel_l2_le_mul_sqfreeTotientInv hN1 ⌊(N : ℝ) ^ η⌋₊ ω
    calc
      ramanujanModelL2 ⌊(N : ℝ) ^ η⌋₊ ω N / ((N : ℝ) * Real.log (N : ℝ))
        ≤ ((N : ℝ) * ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ η⌋₊, sqfreeTotientInv q) /
            ((N : ℝ) * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right hle (mul_pos hNr hlogN_pos).le
      _ = (∑ q ∈ Icc 1 ⌊(N : ℝ) ^ η⌋₊, sqfreeTotientInv q) / Real.log (N : ℝ) :=
          mul_div_mul_left _ _ hNr.ne'

/-! ## §3. Unconditional Polynomial Major-Arc `L²` Share `η` and Complementary Minor-Arc Share -/

private lemma abs_moebius_le_one_l2 (q : ℕ) : |(moebius q : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree q
  · have hr : ((moebius q : ℝ)) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hsq
    have habs : |(moebius q : ℝ)| ^ 2 = 1 := by rw [sq_abs, hr]
    nlinarith only [habs, abs_nonneg (moebius q : ℝ)]
  · rw [moebius_eq_zero_of_not_squarefree hsq]
    norm_num

private lemma norm_dyadicPrimeGridSum_le_mul_log_local {R N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    ‖dyadicPrimeGridSum R N r‖ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  unfold dyadicPrimeGridSum
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hNr]
  calc
    ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * r / R)‖
      ≤ ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
        rw [norm_mul, norm_ex, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg hp_pos)]
    _ ≤ ∑ _p ∈ Ioc N (2 * N), Real.log (2 * (N : ℝ)) := by
        refine (sum_le_sum fun p hp => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => Real.log_nonneg h2N1)
        exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.pos)
          (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2)
    _ = (N : ℝ) * Real.log (2 * (N : ℝ)) := by
        rw [sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul]

private lemma abs_norm_sq_sub_norm_sq_le (u v : ℂ) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have hfac : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v)
    (add_nonneg (norm_nonneg u) (norm_nonneg v))

private lemma tendsto_polyMajorArc_model_diff_zero {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω)
    (hsum_exp : 3 * η + 2 * ω < 1 / 50) :
    Tendsto
      (fun N : ℕ =>
        ((1 / ((5 * N : ℕ) : ℝ)) *
            ∑ r ∈ polyMajorArcGrid η ω N, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 -
          ramanujanModelL2 ⌊(N : ℝ) ^ η⌋₊ ω N) /
          ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨N₀, hM_approx⟩ := exists_norm_sum_primeLog_majorArc_sub_le
  set δ : ℝ := (1 / 50 - (3 * η + 2 * ω)) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hsum_exp]
  have ht_disj : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - (2 * η + ω))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith only [hη, hω, hsum_exp])).comp tendsto_natCast_atTop_atTop
  have h_o_log : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
    have ho := (isLittleO_log_rpow_atTop (r := δ / 2) (half_pos hδ_pos)).bound (c := (1 : ℝ)) one_pos
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
      eventually_ge_atTop 3] with N hN hN3
    have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith only [hNr])),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hNr]) _)] at hN
    exact hN
  have hdecay :
      Tendsto (fun N : ℕ => (80 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 80 * (1 + 2 * Real.pi))).mul
        ((tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay)
  filter_upwards [eventually_ge_atTop (max N₀ 6), ht_disj.eventually_gt_atTop 2, h_o_log]
    with N hN_max hdisj_pow hlog_δ
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN_max
  have hN6 : 6 ≤ N := (le_max_right _ _).trans hN_max
  have hNr6 : (6 : ℝ) ≤ N := by exact_mod_cast hN6
  have hNpos : (0 : ℝ) < N := by linarith only [hNr6]
  have hNr1 : (1 : ℝ) ≤ N := by linarith only [hNr6]
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    linarith only [h3, hNr6]
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN_ge1
  have hW1 : 1 ≤ (N : ℝ) ^ ω := Real.one_le_rpow hNr1 hω.le
  have hQ_le : (⌊(N : ℝ) ^ η⌋₊ : ℝ) ≤ (N : ℝ) ^ η := Nat.floor_le (Real.rpow_nonneg hNpos.le η)
  have hQ2W : 2 * (⌊(N : ℝ) ^ η⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ ω < (N : ℝ) := by
    have hsq : (⌊(N : ℝ) ^ η⌋₊ : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * η) := by
      calc
        (⌊(N : ℝ) ^ η⌋₊ : ℝ) ^ 2
          ≤ ((N : ℝ) ^ η) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = (N : ℝ) ^ (2 * η) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf
    calc
      2 * (⌊(N : ℝ) ^ η⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ ω
        ≤ 2 * (N : ℝ) ^ (2 * η) * (N : ℝ) ^ ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two)
            (Real.rpow_nonneg hNpos.le ω)
      _ = 2 * (N : ℝ) ^ (2 * η + ω) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]
      _ < (N : ℝ) ^ (1 - (2 * η + ω)) * (N : ℝ) ^ (2 * η + ω) :=
          mul_lt_mul_of_pos_right hdisj_pow (Real.rpow_pos_of_pos hNpos _)
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
  have hdisj_arcs :
      (fareyCenters ⌊(N : ℝ) ^ η⌋₊ : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun qa => polyInnerArc ω N qa.1 qa.2) :=
    fun qa₁ h₁ qa₂ h₂ hne => disjoint_innerMajorArc (by omega) hQ2W h₁ h₂ hne
  have hbiUnion :
      ∑ r ∈ polyMajorArcGrid η ω N, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 =
        ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ η⌋₊,
          ∑ r ∈ polyInnerArc ω N qa.1 qa.2, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 :=
    sum_biUnion hdisj_arcs
  unfold ramanujanModelL2
  rw [Real.norm_eq_abs, hbiUnion, ← mul_sub, ← sum_sub_distrib]
  have hqa_err : ∀ qa ∈ fareyCenters ⌊(N : ℝ) ^ η⌋₊,
      |∑ r ∈ polyInnerArc ω N qa.1 qa.2, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 -
        ∑ r ∈ polyInnerArc ω N qa.1 qa.2,
          ‖(((moebius qa.1 : ℤ) : ℂ) / (qa.1.totient : ℂ)) *
            dyadicIntervalGridSum N (circOffset (5 * N) qa.1 qa.2 r)‖ ^ 2| ≤
        (11 * (N : ℝ) ^ ω) *
          ((N : ℝ) ^ η * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ ω) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
    intro qa hqa
    rcases qa with ⟨q, a⟩
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range] at hqa
    rcases hqa with ⟨⟨⟨hq1, hqQ⟩, _⟩, _, hcop⟩
    have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqr_1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqr_le : (q : ℝ) ≤ (N : ℝ) ^ η :=
      (show (q : ℝ) ≤ ⌊(N : ℝ) ^ η⌋₊ by exact_mod_cast hqQ).trans hQ_le
    have hqN : q < N := by
      have hr : (q : ℝ) < N := by
        have hq_sq : (q : ℝ) ≤ (⌊(N : ℝ) ^ η⌋₊ : ℝ) ^ 2 := by
          have hnat : q ≤ ⌊(N : ℝ) ^ η⌋₊ * ⌊(N : ℝ) ^ η⌋₊ := hqQ.trans (Nat.le_mul_self _)
          simpa only [Nat.cast_mul, sq] using (show (q : ℝ) ≤ _ by exact_mod_cast hnat)
        have h2q : 2 * (q : ℝ) ≤ 2 * (⌊(N : ℝ) ^ η⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ ω := by
          nlinarith only [hq_sq, hW1]
        linarith only [hqr_pos, h2q, hQ2W]
      exact_mod_cast hr
    rw [← sum_sub_distrib]
    have hr_err : ∀ r ∈ polyInnerArc ω N q a,
        |‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 -
          ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2| ≤
          (N : ℝ) ^ η * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ ω) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ))) := by
      intro r hr
      have hθW : |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ ω / (N : ℝ) := (mem_filter.mp hr).2
      have hθN : |circOffset (5 * N) q a r| * (N : ℝ) ≤ (N : ℝ) ^ ω := (le_div_iff₀ hNpos).mp hθW
      obtain ⟨m, hm_eq⟩ := eq_int_add_fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)
      have hgrid_eq :
          dyadicPrimeGridSum (5 * N) N r =
            ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
              (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + circOffset (5 * N) q a r)) := by
        unfold dyadicPrimeGridSum
        refine sum_congr rfl fun p _ => ?_
        congr 1; rw [mul_div_assoc]
        refine ex_natCast_mul_of_eq_add_int p m ?_
        unfold circOffset; linarith only [hm_eq]
      have hdiff_AB :
          ‖dyadicPrimeGridSum (5 * N) N r -
              (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ≤
            (N : ℝ) ^ η * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ ω) := by
        rw [hgrid_eq]
        unfold dyadicIntervalGridSum
        refine (hM_approx N hN0 a q hcop hq1 hqN (circOffset (5 * N) q a r) (2 * N)
          (by omega) le_rfl).trans ?_
        have hlogq : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log hqr_pos (by exact_mod_cast hqN.le)
        have hbr1 : (q : ℝ) * (8 + Real.log q) ≤ (N : ℝ) ^ η * (8 + Real.log (N : ℝ)) :=
          mul_le_mul hqr_le (by linarith only [hlogq])
            (add_nonneg (by norm_num) (Real.log_nonneg hqr_1)) (Real.rpow_nonneg hNpos.le η)
        have hbr2 : 1 + 2 * Real.pi * |circOffset (5 * N) q a r| * (N : ℝ) ≤
            1 + 2 * Real.pi * (N : ℝ) ^ ω := by
          have := mul_le_mul_of_nonneg_left hθN (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          linarith only [this]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hNpos.le _))
          hbr2 (by positivity) (by positivity)
      have hsum_AB :
          ‖dyadicPrimeGridSum (5 * N) N r‖ +
              ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ≤
            2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
        have hA := norm_dyadicPrimeGridSum_le_mul_log_local (R := 5 * N) (by omega) r
        have hB :
            ‖(((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ≤
              (N : ℝ) * Real.log (2 * (N : ℝ)) := by
          rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
          have htot1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
          have hdiv1 : |(moebius q : ℝ)| / (q.totient : ℝ) ≤ 1 :=
            (div_le_one (lt_of_lt_of_le zero_lt_one htot1)).mpr
              ((abs_moebius_le_one_l2 q).trans htot1)
          have hl2N_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) :=
            hlogN_ge1.trans (Real.log_le_log hNpos (by linarith only [hNr6]))
          calc
            (|(moebius q : ℝ)| / (q.totient : ℝ)) *
                ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖
              ≤ 1 * (N : ℝ) :=
                mul_le_mul hdiv1 (norm_dyadicIntervalGridSum_le N _) (norm_nonneg _) zero_le_one
            _ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) := by
                rw [one_mul]; exact le_mul_of_one_le_right hNpos.le hl2N_ge1
        linarith only [hA, hB]
      exact (abs_norm_sq_sub_norm_sq_le _ _).trans
        (mul_le_mul hdiff_AB hsum_AB
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
    have hcard_arc : ((polyInnerArc ω N q a).card : ℝ) ≤ 11 * (N : ℝ) ^ ω := by
      have hc := card_innerMajorArc_le (rfl : 5 * N = 5 * N) (by omega)
        (Real.rpow_nonneg hNpos.le ω) q a
      unfold polyInnerArc
      linarith only [hc, hW1]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hr_err)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith only [hNr1])
    have h8_nn : 0 ≤ 8 + Real.log (N : ℝ) := add_nonneg (by norm_num) hlogN_pos.le
    exact mul_le_mul_of_nonneg_right hcard_arc (by positivity)
  have hcard_fc : ((fareyCenters ⌊(N : ℝ) ^ η⌋₊).card : ℝ) ≤ (N : ℝ) ^ (2 * η) := by
    have hsub : fareyCenters ⌊(N : ℝ) ^ η⌋₊ ⊆
        (Icc 1 ⌊(N : ℝ) ^ η⌋₊) ×ˢ (range ⌊(N : ℝ) ^ η⌋₊) := by
      intro qa hqa
      simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range] at hqa ⊢
      exact ⟨hqa.1.1, lt_of_lt_of_le hqa.2.1 hqa.1.1.2⟩
    have hnat : (fareyCenters ⌊(N : ℝ) ^ η⌋₊).card ≤ ⌊(N : ℝ) ^ η⌋₊ * ⌊(N : ℝ) ^ η⌋₊ := by
      simpa [card_product, Nat.card_Icc, card_range] using card_le_card hsub
    have hcr : ((fareyCenters ⌊(N : ℝ) ^ η⌋₊).card : ℝ) ≤ (⌊(N : ℝ) ^ η⌋₊ : ℝ) ^ 2 := by
      simpa only [Nat.cast_mul, sq] using (show _ ≤ _ by exact_mod_cast hnat)
    exact hcr.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf))
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith only [hNr1])
  have h8_nn : 0 ≤ 8 + Real.log (N : ℝ) := add_nonneg (by norm_num) hlogN_pos.le
  have hsum_fc := ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hqa_err)).trans
    (by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_fc (by positivity))
  have h5N_pos : (0 : ℝ) < ((5 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 5 * N by omega)
  rw [abs_div, abs_mul, abs_of_pos (one_div_pos.mpr h5N_pos),
    abs_of_pos (mul_pos hNpos hlogN_pos)]
  have h1r_δ : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := Real.one_le_rpow hNr1 (half_pos hδ_pos).le
  have h8log_le : 8 + Real.log (N : ℝ) ≤ 9 * (N : ℝ) ^ (δ / 2) := by
    linarith only [hlog_δ, h1r_δ]
  have hl2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (δ / 2) := by
    rw [Real.log_mul two_ne_zero hNpos.ne']
    have hl2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log two_pos (by linarith only [hNr6])
    linarith only [hl2, hlog_δ]
  have h1pi_le : 1 + 2 * Real.pi * (N : ℝ) ^ ω ≤ (1 + 2 * Real.pi) * (N : ℝ) ^ ω := by
    linarith only [hW1]
  have hnum_le :
      (1 / ((5 * N : ℕ) : ℝ)) *
          ((N : ℝ) ^ (2 * η) *
            ((11 * (N : ℝ) ^ ω) *
              ((N : ℝ) ^ η * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
                (1 + 2 * Real.pi * (N : ℝ) ^ ω) *
                (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))))) ≤
        (80 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (1 - δ) := by
    have hinner :
        (N : ℝ) ^ η * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ ω) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ))) ≤
          (36 * (1 + 2 * Real.pi)) * (N : ℝ) *
            ((N : ℝ) ^ η * (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (N : ℝ) ^ ω * (N : ℝ) ^ (δ / 2)) := by
      have hm1 : (N : ℝ) ^ η * (8 + Real.log (N : ℝ)) ≤
          (N : ℝ) ^ η * (9 * (N : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left h8log_le (Real.rpow_nonneg hNpos.le η)
      have hm2 : 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) ≤
          2 * (N : ℝ) * (2 * (N : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left hl2N_le (by positivity)
      calc
        (N : ℝ) ^ η * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ ω) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))
          ≤ ((N : ℝ) ^ η * (9 * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              ((1 + 2 * Real.pi) * (N : ℝ) ^ ω)) *
              (2 * (N : ℝ) * (2 * (N : ℝ) ^ (δ / 2))) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg hNpos.le _))
                h1pi_le (by positivity) (by positivity))
              hm2 (mul_nonneg (by positivity) hlog2N_nn) (by positivity)
        _ = (36 * (1 + 2 * Real.pi)) * (N : ℝ) *
              ((N : ℝ) ^ η * (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (49 / 50 : ℝ) *
                (N : ℝ) ^ ω * (N : ℝ) ^ (δ / 2)) := by ring
    calc
      (1 / ((5 * N : ℕ) : ℝ)) *
          ((N : ℝ) ^ (2 * η) *
            ((11 * (N : ℝ) ^ ω) *
              ((N : ℝ) ^ η * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
                (1 + 2 * Real.pi * (N : ℝ) ^ ω) *
                (2 * (N : ℝ) * Real.log (2 * (N : ℝ))))))
        ≤ (1 / ((5 * N : ℕ) : ℝ)) *
            ((N : ℝ) ^ (2 * η) *
              ((11 * (N : ℝ) ^ ω) *
                ((36 * (1 + 2 * Real.pi)) * (N : ℝ) *
                  ((N : ℝ) ^ η * (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (49 / 50 : ℝ) *
                    (N : ℝ) ^ ω * (N : ℝ) ^ (δ / 2))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity))
            (by positivity)
      _ = ((396 / 5 : ℝ) * (1 + 2 * Real.pi)) *
            ((N : ℝ) ^ (2 * η) * (N : ℝ) ^ ω * (N : ℝ) ^ η * (N : ℝ) ^ (δ / 2) *
              (N : ℝ) ^ (49 / 50 : ℝ) * (N : ℝ) ^ ω * (N : ℝ) ^ (δ / 2)) := by
          push_cast
          field_simp [hNpos.ne']
      _ = ((396 / 5 : ℝ) * (1 + 2 * Real.pi)) * (N : ℝ) ^ (1 - δ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
            ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          congr 2
          dsimp only [δ]
          ring
      _ ≤ (80 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (1 - δ) := by
          have hnn := Real.rpow_nonneg hNpos.le (1 - δ)
          have hpi : 0 ≤ 1 + 2 * Real.pi := by positivity
          nlinarith only [hnn, hpi]
  have hstep1 := div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hsum_fc (by positivity)).trans hnum_le)
    (mul_pos hNpos hlogN_pos).le
  refine hstep1.trans ?_
  have hlog_ge1_div :
      ((80 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (1 - δ)) / ((N : ℝ) * Real.log (N : ℝ)) ≤
        ((80 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (1 - δ)) / ((N : ℝ) * 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlogN_ge1 hNpos.le)
  refine hlog_ge1_div.trans_eq ?_
  rw [mul_one, show (N : ℝ) = (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
  conv_lhs =>
    rw [mul_div_assoc, ← Real.rpow_sub hNpos, ← Real.rpow_one (N : ℝ)]
  congr 2
  ring

/-- **Unconditional exact `L²` energy share `η` for polynomial major arcs** whenever `0 < η`,
`0 < ω`, and `3 η + 2 ω < 1 / 50`. -/
theorem tendsto_polyMajorArcGrid_l2_share_unconditional {η ω : ℝ}
    (hη : 0 < η) (hω : 0 < ω) (hsum_exp : 3 * η + 2 * ω < 1 / 50) :
    Tendsto
      (fun N : ℕ =>
        (∑ r ∈ polyMajorArcGrid η ω N, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2) /
          (∑ r ∈ range (5 * N), ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2))
      atTop (𝓝 η) := by
  have hmaj_norm :
      Tendsto
        (fun N : ℕ =>
          ((1 / ((5 * N : ℕ) : ℝ)) *
              ∑ r ∈ polyMajorArcGrid η ω N, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2) /
            ((N : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 η) := by
    have h := (tendsto_polyMajorArc_model_diff_zero hη hω hsum_exp).add
      (tendsto_ramanujanModel_l2_share_eq_eta hη hω)
    rw [zero_add] at h
    exact h.congr (fun N => by rw [← add_div, sub_add_cancel])
  have htot_norm := tendsto_sum_dyadicPrimeLogSq_div
  have hquot := hmaj_norm.div htot_norm one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN2
  have h2NR : 2 * N < 5 * N := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h5Nr : ((5 * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 5 * N ≠ 0 by omega)
  have hlog_ne : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  rw [sum_norm_sq_dyadicPrimeGridSum h2NR]
  field_simp [hNr, h5Nr, hlog_ne]

/-- **Unconditional exact `1 / 3000` `L²` energy share on `majorArcGrid N`.** -/
theorem tendsto_majorArcGrid_l2_share :
    Tendsto
      (fun N : ℕ =>
        (∑ r ∈ majorArcGrid N, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2) /
          (∑ r ∈ range (5 * N), ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2))
      atTop (𝓝 (1 / 3000 : ℝ)) := by
  simpa only [polyMajorArcGrid_stage2_eq] using
    tendsto_polyMajorArcGrid_l2_share_unconditional
      (by norm_num : (0 : ℝ) < 1 / 3000)
      (by norm_num : (0 : ℝ) < 1 / 1000)
      (by norm_num : 3 * (1 / 3000 : ℝ) + 2 * (1 / 1000 : ℝ) < 1 / 50)

/-- **Unconditional exact `2999 / 3000` `L²` energy share on the minor arcs**
`(range (5 * N)).filter (· ∉ majorArcGrid N)`. -/
theorem tendsto_minorArcGrid_l2_share :
    Tendsto
      (fun N : ℕ =>
        (∑ r ∈ (range (5 * N)).filter (fun r => r ∉ majorArcGrid N),
            ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2) /
          (∑ r ∈ range (5 * N), ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2))
      atTop (𝓝 (2999 / 3000 : ℝ)) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_majorArcGrid_l2_share
  have hnum : (1 : ℝ) - 1 / 3000 = 2999 / 3000 := by norm_num
  rw [hnum] at hsub
  have htot_pos : ∀ᶠ N : ℕ in atTop,
      0 < ∑ r ∈ range (5 * N), ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 := by
    filter_upwards [tendsto_sum_dyadicPrimeLogSq_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 2] with N hgt hN2
    have h2NR : 2 * N < 5 * N := by omega
    have h5Nr : (0 : ℝ) < ((5 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 5 * N by omega)
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hsum_pos : 0 < ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
      have h := (lt_div_iff₀ (mul_pos hNr hlog_pos)).mp hgt
      linarith only [h, mul_pos hNr hlog_pos]
    rw [sum_norm_sq_dyadicPrimeGridSum h2NR]
    exact mul_pos h5Nr hsum_pos
  refine hsub.congr' ?_
  filter_upwards [htot_pos] with N hpos
  have hpart := (sum_filter_add_sum_filter_not (range (5 * N))
    (fun r : ℕ => r ∈ majorArcGrid N)
    (fun r => ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2)).symm
  have hmaj_eq : (range (5 * N)).filter (fun r : ℕ => r ∈ majorArcGrid N) = majorArcGrid N := by
    ext r
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hr => majorArcGrid_subset N hr
  rw [hmaj_eq] at hpart
  rw [one_sub_div hpos.ne']
  congr 1
  linarith only [hpart]

/-- **Single-target Parseval obstruction across polynomial major arcs:** for every `0 < η`,
`0 < ω` with `3 η + 2 ω < 1 / 50`, eventually in `N` the minor-arc `L²` energy dominates the
real major-arc contribution at **every** target `M ∈ ℕ`. -/
theorem eventually_polyMajorArcGrid_minorArc_l2_obstruction {η ω : ℝ}
    (hη : 0 < η) (hω : 0 < ω) (hsum_exp : 3 * η + 2 * ω < 1 / 50) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (∑ r ∈ polyMajorArcGrid η ω N,
          dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))).re ≤
        ∑ r ∈ (range (5 * N)).filter (fun r => r ∉ polyMajorArcGrid η ω N),
          ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 := by
  have hlt_half : η < 1 / 2 := by linarith only [hω, hsum_exp]
  filter_upwards [(tendsto_polyMajorArcGrid_l2_share_unconditional hη hω hsum_exp).eventually
    (lt_mem_nhds hlt_half)] with N hshare M
  by_contra hnot
  rw [not_le] at hnot
  have hmaj_eq :
      (range (5 * N)).filter (fun r : ℕ => r ∈ polyMajorArcGrid η ω N) =
        polyMajorArcGrid η ω N := by
    ext r
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hr => polyMajorArcGrid_subset η ω N hr
  rw [← hmaj_eq] at hnot
  have hhalf := minorArc_l2_domination_requires_half_energy (range (5 * N))
    (fun r => r ∈ polyMajorArcGrid η ω N)
    (dyadicPrimeGridSum (5 * N) N)
    (fun r => ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))))
    (fun r _ => (norm_ex _).le) hnot
  rw [hmaj_eq] at hhalf
  have htot_pos : 0 < ∑ r ∈ range (5 * N), ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 := by
    have hnn : 0 ≤ ∑ r ∈ polyMajorArcGrid η ω N, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hhalf, hnn]
  have hgt_half :
      (1 / 2 : ℝ) <
        (∑ r ∈ polyMajorArcGrid η ω N, ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2) /
          (∑ r ∈ range (5 * N), ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2) :=
    (lt_div_iff₀ htot_pos).mpr hhalf
  linarith only [hshare, hgt_half]

/-- **Single-target Parseval obstruction on `majorArcGrid N`:** for all sufficiently large `N` and
every target `M ∈ ℕ`, the minor-arc `L²` energy strictly dominates any target-blind `L²` majorant
of the polynomial major-arc sum. -/
theorem eventually_majorArcGrid_minorArc_l2_obstruction :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (∑ r ∈ majorArcGrid N,
          dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))).re ≤
        ∑ r ∈ (range (5 * N)).filter (fun r => r ∉ majorArcGrid N),
          ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 := by
  simpa only [polyMajorArcGrid_stage2_eq] using
    eventually_polyMajorArcGrid_minorArc_l2_obstruction
      (by norm_num : (0 : ℝ) < 1 / 3000)
      (by norm_num : (0 : ℝ) < 1 / 1000)
      (by norm_num : 3 * (1 / 3000 : ℝ) + 2 * (1 / 1000 : ℝ) < 1 / 50)

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_dyadicIntervalGridSum_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_dyadicPrimeGridSum
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.tendsto_sum_dyadicPrimeLogSq_div
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.ramanujanModel_l2_le_mul_sqfreeTotientInv
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.tendsto_ramanujanModel_l2_share_eq_eta
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.tendsto_polyMajorArcGrid_l2_share_unconditional
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.tendsto_majorArcGrid_l2_share
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.tendsto_minorArcGrid_l2_share
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.eventually_polyMajorArcGrid_minorArc_l2_obstruction
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.eventually_majorArcGrid_minorArc_l2_obstruction
