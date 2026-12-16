import GaloisForLFunctions.PrimeExponentialSums.MajorArcs

/-!
# Sharp `2 L ≤ R'` Beurling–Selberg Minorant Threshold, Disjoint Torsion-Fejér Congruence Majorant, and `L = R'` Partition-of-Unity Recovery

On the Nyquist-compressed auxiliary circle `ℤ/(Q₀ R')ℤ` (`M - 1 ≤ Q₀ R'`), widening the `Q₀`
torsion points `{R' b : b < Q₀}` to symmetric frequency bands `δ ∈ Ioo (-L) L` exposes the exact
analytic boundary between one-sided minorization and non-negative Fejér majorization:

1. **Sharp `2 L ≤ R'` Beurling–Selberg disjoint-torsion minorant classification
   (`bandlimited_minorant_test_pairing_eq`,
   `disjoint_torsion_minorant_zero_mode_nonpos`,
   `proper_symmetric_support_iff`,
   `full_circle_uniform_minorant_pos`):**
   - For every `R' ≥ 2`, `1 ≤ L` with `2 * L ≤ R'`, and `W : ℤ → ℝ`, pairing
     `Ŵ_{R', L}(k) = ∑_{δ ∈ Ioo (-L) L} W(δ) e(k δ / R')` against the zero-vanishing non-negative
     test polynomial `‖1 - e(k L / R')‖²` evaluates identically to `2 R' W(0)`.
   - Consequently, any one-sided minorant (`Re Ŵ_{R', L}(k) ≤ 0` for all `1 ≤ k < R'`) must satisfy
     `W(0) ≤ 0` and `∑_{k < R'} Re Ŵ_{R', L}(k) = R' W(0) ≤ 0`.
   - Since `(Ioo (-(L : ℤ)) (L : ℤ)).card < R' ↔ 2 * L ≤ R'`, no proper symmetric band strictly
     smaller than `R'` admits a positive-mean minorant, whereas `R'` uniform frequencies achieve
     `(1 / R') ∑_{r < R'} e(k r / R') = 1_{k = 0}` with zero-mode weight `1 / R' > 0`.

2. **Disjoint torsion-Fejér congruence-localized majorant and `L = R'` overlap recovery
   (`torsion_window_map_injOn`,
   `fejer_double_sum_eq_tent_sum`,
   `fejer_torsion_majorArc_eq_congruent_fejer_sum`,
   `fejer_torsion_majorArc_ge_goldbach`,
   `fejer_torsion_full_bandwidth_eq_goldbach`,
   `fejer_adjacent_overlap_weights_sum_eq_one`):**
   - Whenever `2 * L - 1 ≤ R'`, `(b, δ) ∈ range Q₀ ×ˢ Ioo (-L) L` injects into `range (Q₀ * R')`
     as `Q₀ (2 L - 1)` disjoint major-arc frequencies around `{R' b : b < Q₀}`.
   - For every `L ≥ 1`, the torsion-Fejér functional `ℱ_{Q₀, R', L}(M; u)` equals `G_u(M)` plus a
     non-negative Fejér-squared sum over off-target congruent pairs `(n₁ + n₂) % Q₀ = M % Q₀`,
     giving `G_u(M) ≤ (ℱ_{Q₀, R', L}(M; u)).re` whenever `u ≥ 0`.
   - At full overlap bandwidth `L = R'`, adjacent tent weights sum to `1` and every off-target
     congruent Fejér sum vanishes identically, recovering `ℱ_{Q₀, R', R'}(M; u) = G_u(M)`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Sharp `2 L ≤ R'` Beurling–Selberg Disjoint-Torsion Minorant Classification -/

/-- Symmetric bandlimited progression kernel on `ℤ/R'ℤ` supported on `Ioo (-L) L`:
`Ŵ_{R', L}(k) = ∑_{δ ∈ Ioo (-L) L} W(δ) e(k δ / R')`. -/
def bandlimitedProgKernel (R' L : ℕ) (W : ℤ → ℝ) (k : ℕ) : ℂ :=
  ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
    (W δ : ℂ) * ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ))

private lemma norm_sq_one_sub_ex (θ : ℝ) :
    (((‖1 - ex θ‖ ^ 2 : ℝ)) : ℂ) = 2 - ex θ - ex (-θ) := by
  have hc : (((‖1 - ex θ‖ ^ 2 : ℝ)) : ℂ) = (1 - ex θ) * (starRingEnd ℂ) (1 - ex θ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hc, map_sub, map_one, conj_ex]
  have hprod : ex θ * ex (-θ) = 1 := by
    rw [← ex_add, add_neg_cancel, ex_zero]
  calc
    (1 - ex θ) * (1 - ex (-θ))
      = 1 - ex θ - ex (-θ) + ex θ * ex (-θ) := by ring
    _ = 2 - ex θ - ex (-θ) := by rw [hprod]; ring

/-- **Exact pairing identity against `‖1 - e(k L / R')‖²` (`1 ≤ L`, `2 * L ≤ R'`):**
testing any `Ioo (-L) L`-bandlimited progression kernel against `‖1 - e(k L / R')‖²` annihilates
every nonzero frequency `δ ≠ 0` and evaluates identically to `2 R' W(0)`. -/
theorem bandlimited_minorant_test_pairing_eq {R' L : ℕ}
    (hL : 1 ≤ L) (h2L : 2 * L ≤ R') (W : ℤ → ℝ) :
    ∑ k ∈ range R',
        bandlimitedProgKernel R' L W k *
          (((‖1 - ex ((k : ℝ) * (L : ℝ) / (R' : ℝ))‖ ^ 2 : ℝ)) : ℂ) =
      2 * (R' : ℂ) * (W 0 : ℂ) := by
  have hR'0 : 0 < R' := by omega
  have hexp : ∀ k ∈ range R',
      bandlimitedProgKernel R' L W k *
          (((‖1 - ex ((k : ℝ) * (L : ℝ) / (R' : ℝ))‖ ^ 2 : ℝ)) : ℂ) =
        ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
          (W δ : ℂ) *
            (2 * ex ((δ : ℝ) * (k : ℝ) / (R' : ℝ)) -
              ex ((((δ + (L : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ))) -
              ex ((((δ - (L : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ)))) := by
    intro k _
    unfold bandlimitedProgKernel
    rw [norm_sq_one_sub_ex, sum_mul]
    refine sum_congr rfl fun δ _ => ?_
    have h0 : ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) = ex ((δ : ℝ) * (k : ℝ) / (R' : ℝ)) := by
      congr 1; ring
    have hp : ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) * ex ((k : ℝ) * (L : ℝ) / (R' : ℝ)) =
        ex ((((δ + (L : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ))) := by
      rw [← ex_add]; congr 1; push_cast; ring
    have hm : ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) * ex (-((k : ℝ) * (L : ℝ) / (R' : ℝ))) =
        ex ((((δ - (L : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ))) := by
      rw [← ex_add]; congr 1; push_cast; ring
    calc
      (W δ : ℂ) * ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) *
          (2 - ex ((k : ℝ) * (L : ℝ) / (R' : ℝ)) - ex (-((k : ℝ) * (L : ℝ) / (R' : ℝ))))
        = (W δ : ℂ) *
            (2 * ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) -
              ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) * ex ((k : ℝ) * (L : ℝ) / (R' : ℝ)) -
              ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) * ex (-((k : ℝ) * (L : ℝ) / (R' : ℝ)))) := by
            ring
      _ = _ := by rw [hp, hm, h0]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
      ∑ k ∈ range R',
          (W δ : ℂ) *
            (2 * ex ((δ : ℝ) * (k : ℝ) / (R' : ℝ)) -
              ex ((((δ + (L : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ))) -
              ex ((((δ - (L : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ)))) =
        if δ = 0 then 2 * (R' : ℂ) * (W δ : ℂ) else 0 := by
    intro δ hδ
    obtain ⟨hδ_lo, hδ_hi⟩ := mem_Ioo.mp hδ
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    have hd0 : |δ| < (R' : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hdp : |δ + (L : ℤ)| < (R' : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hdm : |δ - (L : ℤ)| < (R' : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hp_ne : δ + (L : ℤ) ≠ 0 := by omega
    have hm_ne : δ - (L : ℤ) ≠ 0 := by omega
    rw [sum_ex_mul_div hR'0 hd0, sum_ex_mul_div hR'0 hdp, sum_ex_mul_div hR'0 hdm,
      if_neg hp_ne, if_neg hm_ne, sub_zero, sub_zero]
    by_cases h0 : δ = 0
    · rw [if_pos h0, if_pos h0]; ring
    · rw [if_neg h0, if_neg h0, mul_zero, mul_zero]
  have h0_mem : (0 : ℤ) ∈ Ioo (-(L : ℤ)) (L : ℤ) := mem_Ioo.mpr ⟨by omega, by omega⟩
  rw [sum_congr rfl hinner, sum_ite_eq' (Ioo (-(L : ℤ)) (L : ℤ)) 0, if_pos h0_mem]

/-- **Beurling–Selberg disjoint-torsion minorant zero-mode collapse (`1 ≤ L`, `2 * L ≤ R'`):**
if `Re Ŵ_{R', L}(k) ≤ 0` on all off-target progression shifts `k ∈ Ico 1 R'`, then `W(0) ≤ 0` and
`∑_{k < R'} Re Ŵ_{R', L}(k) = R' W(0) ≤ 0`. -/
theorem disjoint_torsion_minorant_zero_mode_nonpos {R' L : ℕ}
    (hL : 1 ≤ L) (h2L : 2 * L ≤ R') {W : ℤ → ℝ}
    (hmin : ∀ k ∈ Ico 1 R', (bandlimitedProgKernel R' L W k).re ≤ 0) :
    W 0 ≤ 0 ∧ ∑ k ∈ range R', (bandlimitedProgKernel R' L W k).re ≤ 0 := by
  have hR'0 : 0 < R' := by omega
  have hpair := congrArg Complex.re (bandlimited_minorant_test_pairing_eq hL h2L W)
  have hrhs_re : (2 * (R' : ℂ) * (W 0 : ℂ)).re = 2 * (R' : ℝ) * W 0 := by
    have hc : 2 * (R' : ℂ) * (W 0 : ℂ) = (((2 * (R' : ℝ) * W 0 : ℝ)) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_re]
  rw [hrhs_re, Complex.re_sum] at hpair
  have hsplit : range R' = insert 0 (Ico 1 R') := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)] at hpair
  have hk0_zero :
      (bandlimitedProgKernel R' L W 0 *
        (((‖1 - ex (((0 : ℕ) : ℝ) * (L : ℝ) / (R' : ℝ))‖ ^ 2 : ℝ)) : ℂ)).re = 0 := by
    simp [ex_zero]
  have hrest_nonpos :
      ∑ k ∈ Ico 1 R',
        (bandlimitedProgKernel R' L W k *
          (((‖1 - ex ((k : ℝ) * (L : ℝ) / (R' : ℝ))‖ ^ 2 : ℝ)) : ℂ)).re ≤ 0 := by
    refine sum_nonpos fun k hk => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (hmin k hk) (sq_nonneg _)
  have h2RW_le : 2 * (R' : ℝ) * W 0 ≤ 0 := by linarith
  have hR'r_pos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  have hW0 : W 0 ≤ 0 := by nlinarith
  have hsum_eq : ∑ k ∈ range R', (bandlimitedProgKernel R' L W k).re = (R' : ℝ) * W 0 := by
    have hsum_c : ∑ k ∈ range R', bandlimitedProgKernel R' L W k = (R' : ℂ) * (W 0 : ℂ) := by
      unfold bandlimitedProgKernel
      rw [sum_comm]
      have hrow : ∀ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
          ∑ k ∈ range R', (W δ : ℂ) * ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) =
            if δ = 0 then (R' : ℂ) * (W δ : ℂ) else 0 := by
        intro δ hδ
        obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hδ
        have hcomm : ∀ k : ℕ, ex ((k : ℝ) * (δ : ℝ) / (R' : ℝ)) =
            ex ((δ : ℝ) * (k : ℝ) / (R' : ℝ)) := fun _ => by congr 1; ring
        simp_rw [hcomm]
        rw [← mul_sum, sum_ex_mul_div hR'0 (abs_lt.mpr ⟨by omega, by omega⟩)]
        by_cases h0 : δ = 0
        · rw [if_pos h0, if_pos h0, mul_comm]
        · rw [if_neg h0, if_neg h0, mul_zero]
      have h0_mem : (0 : ℤ) ∈ Ioo (-(L : ℤ)) (L : ℤ) := mem_Ioo.mpr ⟨by omega, by omega⟩
      rw [sum_congr rfl hrow, sum_ite_eq' (Ioo (-(L : ℤ)) (L : ℤ)) 0, if_pos h0_mem]
    have hre := congrArg Complex.re hsum_c
    have hrc : (R' : ℂ) * (W 0 : ℂ) = ((((R' : ℝ) * W 0 : ℝ)) : ℂ) := by push_cast; rfl
    rw [Complex.re_sum, hrc, Complex.ofReal_re] at hre
    exact hre
  exact ⟨hW0, by rw [hsum_eq]; exact mul_nonpos_of_nonneg_of_nonpos hR'r_pos.le hW0⟩

/-- **Exact characterization of proper symmetric frequency supports (`1 ≤ L`):**
`Ioo (-L) L` has cardinality strictly smaller than `R'` if and only if `2 * L ≤ R'`. -/
theorem proper_symmetric_support_iff {R' L : ℕ} (hL : 1 ≤ L) :
    (Ioo (-(L : ℤ)) (L : ℤ)).card < R' ↔ 2 * L ≤ R' := by
  rw [Int.card_Ioo]
  have hcard : ((L : ℤ) - -(L : ℤ) - 1).toNat = 2 * L - 1 := by omega
  rw [hcard]
  omega

/-- **Sharpness at `100%` circle coverage (`R' ≥ 2`):**
across all `R'` frequencies `r ∈ range R'` with positive uniform weight `1 / R' > 0`, the progression
kernel evaluates to `1` at `k = 0` and `0 ≤ 0` on `k ∈ Ico 1 R'`. -/
theorem full_circle_uniform_minorant_pos {R' : ℕ} (hR' : 2 ≤ R') :
    (0 : ℝ) < 1 / (R' : ℝ) ∧
      (∑ r ∈ range R', ((1 / (R' : ℝ) : ℝ) : ℂ) * ex (((0 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ))) = 1 ∧
      ∀ k ∈ Ico 1 R',
        (∑ r ∈ range R', ((1 / (R' : ℝ) : ℝ) : ℂ) * ex ((k : ℝ) * (r : ℝ) / (R' : ℝ))) = 0 := by
  have hR'0 : 0 < R' := by omega
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  refine ⟨by positivity, ?_, ?_⟩
  · simp only [Nat.cast_zero, zero_mul, zero_div, ex_zero, mul_one, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel hR'c
  · intro k hk
    obtain ⟨hk_lo, hk_hi⟩ := mem_Ico.mp hk
    rw [← mul_sum]
    have hrewrite : ∀ r : ℕ,
        ex ((k : ℝ) * (r : ℝ) / (R' : ℝ)) = ex (((k : ℤ) : ℝ) * (r : ℝ) / (R' : ℝ)) :=
      fun _ => by push_cast; rfl
    simp_rw [hrewrite]
    have hd : |(k : ℤ)| < (R' : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hkz : (k : ℤ) ≠ 0 := by omega
    rw [sum_ex_mul_div hR'0 hd, if_neg hkz, mul_zero]

/-! ## §2. Disjoint Torsion-Fejér Congruence-Localized Majorant and `L = R'` Overlap Recovery -/

/-- Frequency index `(R' b + δ) mod (Q₀ R')` in `range (Q₀ * R')` shifted by `Q₀ * R' * L` to ensure
non-negativity for all `δ ≥ -L`. -/
def torsionFreqIdx (Q₀ R' L b : ℕ) (δ : ℤ) : ℕ :=
  ((((R' : ℤ) * (b : ℤ) + δ + (((Q₀ * R' * L : ℕ) : ℤ))).toNat) % (Q₀ * R'))

/-- Torsion-Fejér functional on `ℤ/(Q₀ R')ℤ` normalized to unit target peak at `n₁ + n₂ = M`. -/
def fejerTorsionMajorArc (Q₀ R' L M : ℕ) (u : ℕ → ℝ) : ℂ :=
  (1 / (((Q₀ * L : ℕ) : ℂ))) *
    ∑ b ∈ range Q₀,
      ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
          (∑ n ∈ Ico 1 M,
            (u n : ℂ) *
              ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) ^ 2 *
          ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))

/-- **Disjoint torsion-window injection (`2 * L - 1 ≤ R'`):**
for `Q₀, R', L ≥ 1` with `2 * L - 1 ≤ R'`, `(b, δ) ∈ range Q₀ ×ˢ Ioo (-L) L` maps injectively into
`range (Q₀ * R')`, realizing `Q₀ * (2 * L - 1)` pairwise disjoint major-arc frequencies. -/
theorem torsion_window_map_injOn {Q₀ R' L : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hL : 1 ≤ L) (hdisj : 2 * L - 1 ≤ R') :
    Set.InjOn (fun p : ℕ × ℤ => torsionFreqIdx Q₀ R' L p.1 p.2)
      (((range Q₀ ×ˢ Ioo (-(L : ℤ)) (L : ℤ)) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
  have hQ0 : 0 < Q₀ := by omega
  have hR'0 : 0 < R' := by omega
  let N : ℕ := Q₀ * R'
  have hnonneg : ∀ p ∈ range Q₀ ×ˢ Ioo (-(L : ℤ)) (L : ℤ),
      0 ≤ (R' : ℤ) * (p.1 : ℤ) + p.2 + (((Q₀ * R' * L : ℕ) : ℤ)) := by
    intro p hp
    have hδ_gt : -(L : ℤ) < p.2 := (mem_Ioo.mp (mem_product.mp hp).2).1
    have hN_ge : (L : ℤ) ≤ (((Q₀ * R' * L : ℕ) : ℤ)) := by
      have h1 : 1 * L ≤ (Q₀ * R') * L := Nat.mul_le_mul_right L (mul_pos hQ0 hR'0)
      rw [one_mul] at h1
      exact_mod_cast h1
    have hRb_nn : (0 : ℤ) ≤ (R' : ℤ) * (p.1 : ℤ) := by positivity
    linarith
  intro p₁ hp₁ p₂ hp₂ heq
  have hp1S : p₁ ∈ range Q₀ ×ˢ Ioo (-(L : ℤ)) (L : ℤ) := mem_coe.mp hp₁
  have hp2S : p₂ ∈ range Q₀ ×ˢ Ioo (-(L : ℤ)) (L : ℤ) := mem_coe.mp hp₂
  obtain ⟨hb₁_rng, hδ₁_ioo⟩ := mem_product.mp hp1S
  obtain ⟨hb₂_rng, hδ₂_ioo⟩ := mem_product.mp hp2S
  have hb₁_lt : p₁.1 < Q₀ := mem_range.mp hb₁_rng
  have hb₂_lt : p₂.1 < Q₀ := mem_range.mp hb₂_rng
  obtain ⟨hδ₁_lo, hδ₁_hi⟩ := mem_Ioo.mp hδ₁_ioo
  obtain ⟨hδ₂_lo, hδ₂_hi⟩ := mem_Ioo.mp hδ₂_ioo
  let z₁ : ℤ := (R' : ℤ) * (p₁.1 : ℤ) + p₁.2 + (((Q₀ * R' * L : ℕ) : ℤ))
  let z₂ : ℤ := (R' : ℤ) * (p₂.1 : ℤ) + p₂.2 + (((Q₀ * R' * L : ℕ) : ℤ))
  have hz₁_nn : 0 ≤ z₁ := hnonneg p₁ hp1S
  have hz₂_nn : 0 ≤ z₂ := hnonneg p₂ hp2S
  have hmod_eq : z₁ % (N : ℤ) = z₂ % (N : ℤ) := by
    have h1 : (((z₁.toNat % N : ℕ) : ℤ)) = (z₁.toNat : ℤ) % (N : ℤ) := Int.natCast_emod _ _
    have h2 : (((z₂.toNat % N : ℕ) : ℤ)) = (z₂.toNat : ℤ) % (N : ℤ) := Int.natCast_emod _ _
    have heq_z : (((torsionFreqIdx Q₀ R' L p₁.1 p₁.2 : ℕ) : ℤ)) =
        (((torsionFreqIdx Q₀ R' L p₂.1 p₂.2 : ℕ) : ℤ)) := by exact_mod_cast heq
    unfold torsionFreqIdx at heq_z
    change (((z₁.toNat % N : ℕ) : ℤ)) = (((z₂.toNat % N : ℕ) : ℤ)) at heq_z
    rw [h1, h2, Int.toNat_of_nonneg hz₁_nn, Int.toNat_of_nonneg hz₂_nn] at heq_z
    exact heq_z
  have hN_dvd : (N : ℤ) ∣ (z₁ - z₂) := by
    have hd1 := Int.emod_add_mul_ediv z₁ (N : ℤ)
    have hd2 := Int.emod_add_mul_ediv z₂ (N : ℤ)
    exact ⟨z₁ / (N : ℤ) - z₂ / (N : ℤ), by linarith⟩
  obtain ⟨k, hk⟩ := hN_dvd
  have hdiff_eq :
      (R' : ℤ) * ((p₁.1 : ℤ) - (p₂.1 : ℤ)) + (p₁.2 - p₂.2) = (R' : ℤ) * ((Q₀ : ℤ) * k) := by
    have hNz : (N : ℤ) = (R' : ℤ) * (Q₀ : ℤ) := by dsimp only [N]; push_cast; ring
    dsimp only [z₁, z₂] at hk
    rw [hNz] at hk
    linarith
  have hR_dvd_δ : (R' : ℤ) ∣ (p₁.2 - p₂.2) :=
    ⟨(Q₀ : ℤ) * k - ((p₁.1 : ℤ) - (p₂.1 : ℤ)), by linarith⟩
  obtain ⟨t, ht⟩ := hR_dvd_δ
  have ht0 : t = 0 := by
    have hRz : (0 : ℤ) < (R' : ℤ) := by exact_mod_cast hR'0
    have hlo : -(R' : ℤ) < (R' : ℤ) * t := by rw [← ht]; omega
    have hhi : (R' : ℤ) * t < (R' : ℤ) := by rw [← ht]; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : t ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ t := by omega
      nlinarith
  have hδ_eq : p₁.2 = p₂.2 := by rw [ht0, mul_zero] at ht; linarith
  have hb_mul : (R' : ℤ) * ((p₁.1 : ℤ) - (p₂.1 : ℤ) - (Q₀ : ℤ) * k) = 0 := by linarith
  have hRz_ne : (R' : ℤ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hb_dvd : (p₁.1 : ℤ) - (p₂.1 : ℤ) = (Q₀ : ℤ) * k := by
    have hz0 := (mul_eq_zero.mp hb_mul).resolve_left hRz_ne
    linarith
  have hk0 : k = 0 := by
    have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ0
    have hlo : -(Q₀ : ℤ) < (Q₀ : ℤ) * k := by rw [← hb_dvd]; omega
    have hhi : (Q₀ : ℤ) * k < (Q₀ : ℤ) := by rw [← hb_dvd]; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : k ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ k := by omega
      nlinarith
  have hb_eq : p₁.1 = p₂.1 := by rw [hk0, mul_zero] at hb_dvd; omega
  exact Prod.ext hb_eq hδ_eq

private lemma fejer_unnormalized_tent_eq (θ : ℝ) :
    ∀ m : ℕ,
      ∑ j₁ ∈ range (m + 1), ∑ j₂ ∈ range (m + 1),
          ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ) =
        ∑ δ ∈ Ioo (-(((m + 1 : ℕ) : ℤ))) (((m + 1 : ℕ) : ℤ)),
          (((((m + 1 : ℕ) : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ)
  | 0 => by
      have hioo : Ioo (-(((0 + 1 : ℕ) : ℤ))) (((0 + 1 : ℕ) : ℤ)) = {0} := by
        ext δ; simp only [mem_Ioo, mem_singleton]; omega
      rw [hioo, sum_singleton]
      simp [ex_zero]
  | m + 1 => by
      let L : ℕ := m + 1
      change ∑ j₁ ∈ range (L + 1), ∑ j₂ ∈ range (L + 1),
          ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ) =
        ∑ δ ∈ Ioo (-(((L + 1 : ℕ) : ℤ))) (((L + 1 : ℕ) : ℤ)),
          (((((L + 1 : ℕ) : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ)
      rw [Finset.sum_range_succ]
      have hsplit_rows :
          ∑ x ∈ range L, ∑ j₂ ∈ range (L + 1), ex ((((x : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ) =
            (∑ x ∈ range L, ∑ j₂ ∈ range L, ex ((((x : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ)) +
              ∑ x ∈ range L, ex ((((x : ℤ) - (L : ℤ) : ℤ) : ℝ) * θ) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => Finset.sum_range_succ _ L
      rw [hsplit_rows, Finset.sum_range_succ (fun j₂ => ex ((((L : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ)) L]
      have ih := fejer_unnormalized_tent_eq θ m
      change ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ) =
          ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
            ((((L : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ) at ih
      rw [ih]
      have hshell :
          (∑ x ∈ range L, ex ((((x : ℤ) - (L : ℤ) : ℤ) : ℝ) * θ)) +
              ((∑ j₂ ∈ range L, ex ((((L : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ)) +
                ex ((((L : ℤ) - (L : ℤ) : ℤ) : ℝ) * θ)) =
            ∑ δ ∈ Ioo (-(((L + 1 : ℕ) : ℤ))) (((L + 1 : ℕ) : ℤ)), ex ((δ : ℝ) * θ) := by
        have hneg_bij :
            ∑ x ∈ range L, ex ((((x : ℤ) - (L : ℤ) : ℤ) : ℝ) * θ) =
              ∑ δ ∈ Ico (-(L : ℤ)) 0, ex ((δ : ℝ) * θ) := by
          refine sum_bij'
            (fun x _ => (x : ℤ) - (L : ℤ))
            (fun δ _ => (δ + (L : ℤ)).toNat)
            (fun x hx => by
              have hlt := mem_range.mp hx
              exact mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun δ hδ => by
              obtain ⟨hlo, hhi⟩ := mem_Ico.mp hδ
              exact mem_range.mpr (by omega))
            (fun x _ => by omega)
            (fun δ hδ => by
              obtain ⟨hlo, _⟩ := mem_Ico.mp hδ
              omega)
            (fun _ _ => rfl)
        have hpos_bij :
            ∑ j₂ ∈ range L, ex ((((L : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ) =
              ∑ δ ∈ Ico (1 : ℤ) (((L + 1 : ℕ) : ℤ)), ex ((δ : ℝ) * θ) := by
          refine sum_bij'
            (fun j₂ _ => (L : ℤ) - (j₂ : ℤ))
            (fun δ _ => ((L : ℤ) - δ).toNat)
            (fun j₂ hj₂ => by
              have hlt := mem_range.mp hj₂
              exact mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun δ hδ => by
              obtain ⟨hlo, hhi⟩ := mem_Ico.mp hδ
              exact mem_range.mpr (by omega))
            (fun j₂ hj₂ => by
              have hlt := mem_range.mp hj₂
              omega)
            (fun δ hδ => by
              obtain ⟨_, hhi⟩ := mem_Ico.mp hδ
              omega)
            (fun _ _ => rfl)
        rw [hneg_bij, hpos_bij, sub_self]
        have hpart_ioo :
            Ioo (-(((L + 1 : ℕ) : ℤ))) (((L + 1 : ℕ) : ℤ)) =
              insert (0 : ℤ) (Ico (-(L : ℤ)) 0 ∪ Ico (1 : ℤ) (((L + 1 : ℕ) : ℤ))) := by
          ext δ
          simp only [mem_Ioo, mem_insert, mem_union, mem_Ico]
          omega
        have h0_not : (0 : ℤ) ∉ Ico (-(L : ℤ)) 0 ∪ Ico (1 : ℤ) (((L + 1 : ℕ) : ℤ)) := by
          simp only [mem_union, mem_Ico]; omega
        have hdisj_pn : Disjoint (Ico (-(L : ℤ)) 0) (Ico (1 : ℤ) (((L + 1 : ℕ) : ℤ))) := by
          rw [Finset.disjoint_left]
          intro δ h1 h2
          have hi1 := (mem_Ico.mp h1).2
          have hlo2 := (mem_Ico.mp h2).1
          omega
        rw [hpart_ioo, sum_insert h0_not, sum_union hdisj_pn]
        push_cast
        ring
      have hreassoc :
          (∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ((((L : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ)) +
            ∑ x ∈ range L, ex ((((x : ℤ) - (L : ℤ) : ℤ) : ℝ) * θ) +
            ((∑ j₂ ∈ range L, ex ((((L : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ)) +
              ex ((((L : ℤ) - (L : ℤ) : ℤ) : ℝ) * θ)) =
          (∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ((((L : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ)) +
            ∑ δ ∈ Ioo (-(((L + 1 : ℕ) : ℤ))) (((L + 1 : ℕ) : ℤ)), ex ((δ : ℝ) * θ) := by
        rw [add_assoc, hshell]
      rw [hreassoc]
      have hext_ioo :
          ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ((((L : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ) =
            ∑ δ ∈ Ioo (-(((L + 1 : ℕ) : ℤ))) (((L + 1 : ℕ) : ℤ)),
              if δ ∈ Ioo (-(L : ℤ)) (L : ℤ) then
                ((((L : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ)
              else 0 := by
        rw [← sum_filter, filter_mem_eq_inter,
          inter_eq_right.mpr (fun δ hδ => by
            obtain ⟨h1, h2⟩ := mem_Ioo.mp hδ
            exact mem_Ioo.mpr ⟨by omega, by omega⟩)]
      rw [hext_ioo, ← sum_add_distrib]
      refine sum_congr rfl fun δ hδ => ?_
      obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hδ
      by_cases hin : δ ∈ Ioo (-(L : ℤ)) (L : ℤ)
      · rw [if_pos hin]
        push_cast
        ring
      · rw [if_neg hin, zero_add]
        have habs_eq : |δ| = (L : ℤ) := by
          rw [mem_Ioo] at hin
          rcases (show δ = -(L : ℤ) ∨ δ = (L : ℤ) by omega) with rfl | rfl
          · exact abs_neg (L : ℤ) |>.trans (abs_of_nonneg (by positivity))
          · exact abs_of_nonneg (by positivity)
        rw [habs_eq]
        push_cast
        ring

/-- **Discrete Fejér tent identity (`L ≥ 1`):**
`∑_{δ ∈ Ioo (-L) L} (1 - |δ| / L) e(δ θ) = (1 / L) ‖∑_{j ∈ range L} e(j θ)‖²`. -/
theorem fejer_double_sum_eq_tent_sum {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) :
    ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) * ex ((δ : ℝ) * θ) =
      (1 / (L : ℂ)) * (((‖∑ j ∈ range L, ex ((j : ℝ) * θ)‖ ^ 2 : ℝ)) : ℂ) := by
  have hLr : (L : ℝ) ≠ 0 := by positivity
  have hsq :
      (((‖∑ j ∈ range L, ex ((j : ℝ) * θ)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * θ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun j₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j₂ _ => ?_
    rw [conj_ex, ← ex_add]
    congr 1
    push_cast
    ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 1 := ⟨L - 1, by omega⟩
  rw [hsq, fejer_unnormalized_tent_eq θ m, mul_sum]
  refine sum_congr rfl fun δ _ => ?_
  have hcoeff :
      (1 / (((m + 1 : ℕ) : ℂ))) * (((((m + 1 : ℕ) : ℝ) - ((|δ| : ℤ) : ℝ) : ℝ)) : ℂ) =
        (((1 - ((|δ| : ℤ) : ℝ) / (((m + 1 : ℕ) : ℝ)) : ℝ)) : ℂ) := by
    have h1 : (1 : ℝ) - ((|δ| : ℤ) : ℝ) / (((m + 1 : ℕ) : ℝ)) =
        (1 / (((m + 1 : ℕ) : ℝ))) * ((((m + 1 : ℕ) : ℝ) - ((|δ| : ℤ) : ℝ))) := by
      rw [mul_sub, one_div_mul_cancel hLr]; ring
    rw [h1]
    push_cast
    rfl
  rw [← mul_assoc, hcoeff]

/-- **Physical-space congruence-Fejér expansion of `fejerTorsionMajorArc` (`M ≥ 2`, `Q₀, R', L ≥ 1`):**
for every bandwidth `L ≥ 1`, `fejerTorsionMajorArc Q₀ R' L M u` equals `G_u(M)` plus a non-negative
`L⁻²`-normalized Fejér-squared sum over off-target congruent pairs `(n₁ + n₂) % Q₀ = M % Q₀`. -/
theorem fejer_torsion_majorArc_eq_congruent_fejer_sum {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (_hM : 2 ≤ M) (u : ℕ → ℝ) :
    fejerTorsionMajorArc Q₀ R' L M u =
      ((((∑ a ∈ Ico 1 M, u a * u (M - a)) +
          ∑ n₁ ∈ Ico 1 M,
            ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
              (1 / (L : ℝ) ^ 2) *
                ‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                    (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 *
                (u n₁ * u n₂) : ℝ)) : ℂ) := by
  have hQ0 : 0 < Q₀ := by omega
  have hR0 : 0 < R' := by omega
  have hL0 : 0 < L := by omega
  have hQc : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hRr : (R' : ℝ) ≠ 0 := by exact_mod_cast hR0.ne'
  let N : ℕ := Q₀ * R'
  have hNr_ne : (N : ℝ) ≠ 0 := by dsimp only [N]; push_cast; exact mul_ne_zero hQr hRr
  have htor_phase : ∀ b ∈ range Q₀, ∀ δ ∈ Ioo (-(L : ℤ)) (L : ℤ), ∀ n₁ ∈ Ico 1 M, ∀ n₂ ∈ Ico 1 M,
      ex ((n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
          ex ((n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
          ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) =
        ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
          ex ((δ : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ))) := by
    intro b _ δ hδ n₁ _ n₂ _
    have hδ_gt : -(L : ℤ) < δ := (mem_Ioo.mp hδ).1
    let z : ℤ := (R' : ℤ) * (b : ℤ) + δ + (((Q₀ * R' * L : ℕ) : ℤ))
    have hz_nn : 0 ≤ z := by
      dsimp only [z]
      have hNL : (L : ℤ) ≤ (((Q₀ * R' * L : ℕ) : ℤ)) := by
        have h1 : 1 * L ≤ (Q₀ * R') * L := Nat.mul_le_mul_right L (mul_pos hQ0 hR0)
        rw [one_mul] at h1; exact_mod_cast h1
      have hRb : (0 : ℤ) ≤ (R' : ℤ) * (b : ℤ) := by positivity
      linarith
    let q : ℕ := z.toNat / N
    have hdiv : N * q + torsionFreqIdx Q₀ R' L b δ = z.toNat :=
      Nat.div_add_mod z.toNat N
    have htor_r :
        ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) =
          ((R' : ℝ) * (b : ℝ) + (δ : ℝ)) + (N : ℝ) * ((L : ℝ) - (q : ℝ)) := by
      have h1 : (N : ℤ) * (q : ℤ) + ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℤ) = z := by
        have hc : (N : ℤ) * (q : ℤ) + ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℤ) = (z.toNat : ℤ) := by
          exact_mod_cast hdiv
        rwa [Int.toNat_of_nonneg hz_nn] at hc
      have h1r : (N : ℝ) * (q : ℝ) + ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) =
          (R' : ℝ) * (b : ℝ) + (δ : ℝ) + ((Q₀ : ℝ) * (R' : ℝ)) * (L : ℝ) := by
        dsimp only [z] at h1
        exact_mod_cast h1
      have hNr : (N : ℝ) = (Q₀ : ℝ) * (R' : ℝ) := by dsimp only [N]; push_cast; rfl
      rw [← hNr] at h1r
      linarith
    rw [← ex_add, ← ex_add, ← ex_add]
    have harg :
        (n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ) +
            (n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ) +
            -((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) =
          (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ) +
            (δ : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ))) +
          (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) * ((L : ℤ) - (q : ℤ)) : ℤ) : ℝ) := by
      rw [htor_r]
      have hNr : (N : ℝ) = (Q₀ : ℝ) * (R' : ℝ) := by dsimp only [N]; push_cast; rfl
      push_cast
      apply mul_right_cancel₀ hNr_ne
      rw [add_mul, add_mul, div_mul_cancel₀ _ hNr_ne, div_mul_cancel₀ _ hNr_ne,
        neg_mul, div_mul_cancel₀ _ hNr_ne,
        add_mul, add_mul,
        mul_assoc (δ : ℝ), div_mul_cancel₀ _ hNr_ne,
        hNr, ← mul_assoc (((((n₁ : ℝ) + (n₂ : ℝ) - (M : ℝ)) * (b : ℝ)) / (Q₀ : ℝ))),
        div_mul_cancel₀ _ hQr]
      ring
    rw [harg, ex_add_int]
  unfold fejerTorsionMajorArc
  change (1 / (((Q₀ * L : ℕ) : ℂ))) *
      ∑ b ∈ range Q₀, ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
          (∑ n ∈ Ico 1 M,
            (u n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) ^ 2 *
          ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) = _
  have hexp_bδ : ∀ b ∈ range Q₀,
      ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
          (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
            (∑ n ∈ Ico 1 M,
              (u n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) ^ 2 *
            ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) =
        ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
            ((1 / (L : ℂ)) *
              (((‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) := by
    intro b hb
    have hpt : ∀ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
            (∑ n ∈ Ico 1 M,
              (u n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) ^ 2 *
            ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) =
          ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
            (((u n₁ * u n₂ : ℝ) : ℂ) *
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
              ((((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
                ex ((δ : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ)))) := by
      intro δ hδ
      rw [sq, sum_mul, mul_sum, sum_mul]
      refine sum_congr rfl fun n₁ hn₁ => ?_
      rw [mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun n₂ hn₂ => ?_
      rw [Complex.ofReal_mul]
      calc
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
            ((u n₁ : ℂ) * ex ((n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
              ((u n₂ : ℂ) * ex ((n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)))) *
            ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)))
          = (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) * ((u n₁ : ℂ) * (u n₂ : ℂ)) *
              (ex ((n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
                ex ((n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
                ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)))) := by ring
        _ = _ := by rw [htor_phase b hb δ hδ n₁ hn₁ n₂ hn₂]; ring
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun n₂ _ => ?_
    rw [← mul_sum,
      fejer_double_sum_eq_tent_sum hL (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ))]
    have hj_comm :
        (∑ j ∈ range L,
            ex ((j : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ)))) =
          ∑ j ∈ range L,
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ)) := by
      refine sum_congr rfl fun j _ => ?_
      congr 1; ring
    rw [hj_comm, mul_assoc]
  rw [sum_congr rfl hexp_bδ, sum_comm]
  -- Evaluate the `b ∈ range Q₀` orthogonality sum for each `n₁, n₂ ∈ Ico 1 M`.
  have hb_orth : ∀ n₁ ∈ Ico 1 M,
      ∑ b ∈ range Q₀, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
            ((1 / (L : ℂ)) *
              (((‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
        (Q₀ : ℂ) *
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀),
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) := by
    intro n₁ _
    rw [sum_comm]
    have hrow : ∀ n₂ ∈ Ico 1 M,
        ∑ b ∈ range Q₀,
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
          (Q₀ : ℂ) *
            (if (n₁ + n₂) % Q₀ = M % Q₀ then
              ((u n₁ * u n₂ : ℝ) : ℂ) *
                ((1 / (L : ℂ)) *
                  (((‖∑ j ∈ range L,
                      ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ))
             else 0) := by
      intro n₂ _
      let C₁₂ : ℂ :=
        ((u n₁ * u n₂ : ℝ) : ℂ) *
          ((1 / (L : ℂ)) *
            (((‖∑ j ∈ range L,
                ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ))
      have hpull : ∀ b : ℕ,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
            C₁₂ * ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) :=
        fun _ => by dsimp only [C₁₂]; ring
      simp_rw [hpull]
      rw [← mul_sum]
      -- Evaluate `∑ b ∈ range Q₀, ex (((n₁ + n₂ - M) * b) / Q₀)`.
      have hsum_b :
          ∑ b ∈ range Q₀,
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
            if (n₁ + n₂) % Q₀ = M % Q₀ then (Q₀ : ℂ) else 0 := by
        let d : ℤ := ((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)
        let rem : ℤ := d % (Q₀ : ℤ)
        let quo : ℤ := d / (Q₀ : ℤ)
        have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ0
        have hrem_lo : 0 ≤ rem := Int.emod_nonneg d hQz.ne'
        have hrem_hi : rem < (Q₀ : ℤ) := Int.emod_lt_of_pos d hQz
        have hd_eq : d = rem + (Q₀ : ℤ) * quo := (Int.emod_add_mul_ediv d (Q₀ : ℤ)).symm
        have hbt : ∀ b : ℕ,
            ex ((d : ℝ) * (b : ℝ) / (Q₀ : ℝ)) = ex ((rem : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := fun b => by
          have harg : (d : ℝ) * (b : ℝ) / (Q₀ : ℝ) =
              (rem : ℝ) * (b : ℝ) / (Q₀ : ℝ) + (((quo * (b : ℤ) : ℤ) : ℝ)) := by
            have hdc : (d : ℝ) = (rem : ℝ) + (Q₀ : ℝ) * (quo : ℝ) := by exact_mod_cast hd_eq
            rw [hdc]; push_cast
            apply mul_right_cancel₀ hQr
            rw [div_mul_cancel₀ _ hQr, add_mul, add_mul, div_mul_cancel₀ _ hQr]
            ring
          rw [harg, ex_add_int]
        change ∑ b ∈ range Q₀, ex ((d : ℝ) * (b : ℝ) / (Q₀ : ℝ)) = _
        simp_rw [hbt]
        rw [sum_ex_mul_div hQ0 (abs_lt.mpr ⟨by linarith only [hrem_lo, hQz], hrem_hi⟩)]
        have hiff : (rem = 0) ↔ (n₁ + n₂) % Q₀ = M % Q₀ := by
          rw [← Int.dvd_iff_emod_eq_zero]
          have hA : ((n₁ + n₂ : ℕ) : ℤ) =
              (Q₀ : ℤ) * (((n₁ + n₂) / Q₀ : ℕ) : ℤ) + (((n₁ + n₂) % Q₀ : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod (n₁ + n₂) Q₀).symm
          have hB : (M : ℤ) = (Q₀ : ℤ) * ((M / Q₀ : ℕ) : ℤ) + ((M % Q₀ : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod M Q₀).symm
          have h1lt : (n₁ + n₂) % Q₀ < Q₀ := Nat.mod_lt _ hQ0
          have h2lt : M % Q₀ < Q₀ := Nat.mod_lt _ hQ0
          constructor
          · rintro ⟨k, hk⟩
            dsimp only [d] at hk
            set t : ℤ := k - ((((n₁ + n₂) / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ))
            have htd : (((n₁ + n₂) % Q₀ : ℕ) : ℤ) - ((M % Q₀ : ℕ) : ℤ) = (Q₀ : ℤ) * t := by
              dsimp only [t]; linarith
            have ht0 : t = 0 := by
              have hlo : -(Q₀ : ℤ) < (Q₀ : ℤ) * t := by rw [← htd]; omega
              have hhi : (Q₀ : ℤ) * t < (Q₀ : ℤ) := by rw [← htd]; omega
              by_contra hne
              rcases lt_or_gt_of_ne hne with hn | hp
              · have hle : t ≤ -1 := by omega
                nlinarith
              · have hge : 1 ≤ t := by omega
                nlinarith
            rw [ht0, mul_zero] at htd; omega
          · intro heq
            exact ⟨(((n₁ + n₂) / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ),
              by dsimp only [d]; rw [hA, hB, heq]; ring⟩
        by_cases hmod : (n₁ + n₂) % Q₀ = M % Q₀
        · rw [if_pos (hiff.mpr hmod), if_pos hmod]
        · rw [if_neg (fun h => hmod (hiff.mp h)), if_neg hmod]
      rw [hsum_b]
      by_cases hmod : (n₁ + n₂) % Q₀ = M % Q₀
      · rw [if_pos hmod, if_pos hmod]; dsimp only [C₁₂]; ring
      · rw [if_neg hmod, if_neg hmod, mul_zero, mul_zero]
    rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
  rw [sum_congr rfl hb_orth, ← mul_sum]
  have hpre : (1 / (((Q₀ * L : ℕ) : ℂ))) * (Q₀ : ℂ) = 1 / (L : ℂ) := by
    push_cast
    rw [← one_div_mul_one_div, mul_comm (1 / (Q₀ : ℂ)), mul_assoc, one_div_mul_cancel hQc, mul_one]
  rw [← mul_assoc, hpre, mul_sum]
  -- Split `(n₁ + n₂) % Q₀ = M % Q₀` into `n₁ + n₂ = M` (`n₂ = M - n₁`) and `n₁ + n₂ ≠ M`.
  have hsplit_target : ∀ n₁ ∈ Ico 1 M,
      (1 / (L : ℂ)) *
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀),
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
        ((u n₁ * u (M - n₁) : ℝ) : ℂ) +
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
            ((((1 / (L : ℝ) ^ 2) *
                ‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 *
                (u n₁ * u n₂) : ℝ)) : ℂ) := by
    intro n₁ hn₁
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    have hsp := (sum_filter_add_sum_filter_not
      ((Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀))
      (fun n₂ => n₁ + n₂ = M)
      (fun n₂ =>
        ((u n₁ * u n₂ : ℝ) : ℂ) *
          ((1 / (L : ℂ)) *
            (((‖∑ j ∈ range L,
                ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)))).symm
    rw [hsp, mul_add]
    congr 1
    · have hsing :
          ((Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀)).filter (fun n₂ => n₁ + n₂ = M) =
            {M - n₁} := by
        ext n₂
        simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩; omega
        · rintro rfl
          exact ⟨⟨⟨by omega, by omega⟩, by rw [show n₁ + (M - n₁) = M by omega]⟩, by omega⟩
      rw [hsing, sum_singleton]
      have hz0 : (((n₁ + (M - n₁) : ℕ) : ℤ) - (M : ℤ)) = 0 := by omega
      rw [hz0]
      simp only [Int.cast_zero, zero_mul, zero_div, ex_zero, sum_const, card_range, nsmul_eq_mul,
        mul_one, Complex.norm_natCast]
      have hL_cancel :
          (1 / (L : ℂ)) * (((u n₁ * u (M - n₁) : ℝ) : ℂ) *
              ((1 / (L : ℂ)) * ((((L : ℝ) ^ 2 : ℝ)) : ℂ))) =
            ((u n₁ * u (M - n₁) : ℝ) : ℂ) := by
        push_cast
        calc
          (1 / (L : ℂ)) * ((u n₁ : ℂ) * (u (M - n₁) : ℂ) * ((1 / (L : ℂ)) * (L : ℂ) ^ 2))
            = (u n₁ : ℂ) * (u (M - n₁) : ℂ) *
                (((1 / (L : ℂ)) * (L : ℂ)) * ((1 / (L : ℂ)) * (L : ℂ))) := by ring
          _ = (u n₁ : ℂ) * (u (M - n₁) : ℂ) := by
                rw [one_div_mul_cancel hLc, one_mul, mul_one]
      exact hL_cancel
    · rw [filter_filter, mul_sum]
      refine sum_congr rfl fun n₂ _ => ?_
      push_cast
      ring
  rw [sum_congr rfl hsplit_target, sum_add_distrib]
  dsimp only [N]
  push_cast
  rfl

/-- **Disjoint torsion-Fejér majorant inequality (`u ≥ 0`):**
for every non-negative weight `u` on `Ico 1 M` and every `L ≥ 1`,
`∑_{1 ≤ a < M} u(a) u(M - a) ≤ (fejerTorsionMajorArc Q₀ R' L M u).re`. -/
theorem fejer_torsion_majorArc_ge_goldbach {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (hM : 2 ≤ M)
    {u : ℕ → ℝ} (hu : ∀ n ∈ Ico 1 M, 0 ≤ u n) :
    ∑ a ∈ Ico 1 M, u a * u (M - a) ≤ (fejerTorsionMajorArc Q₀ R' L M u).re := by
  rw [fejer_torsion_majorArc_eq_congruent_fejer_sum hQ₀ hR' hL hM u, Complex.ofReal_re]
  have hnonneg :
      0 ≤ ∑ n₁ ∈ Ico 1 M,
            ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
              (1 / (L : ℝ) ^ 2) *
                ‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                    (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 *
                (u n₁ * u n₂) := by
    refine sum_nonneg fun n₁ hn₁ => sum_nonneg fun n₂ hn₂ => ?_
    have hn₂_ico : n₂ ∈ Ico 1 M := (mem_filter.mp hn₂).1
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (hu n₁ hn₁) (hu n₂ hn₂_ico))
  linarith

/-- **Adjacent Fejér tent overlap partition of unity at full bandwidth `L = R'` (`1 ≤ c < R'`):**
at every interior residue `R' b₀ + c`, the Fejér tent weights from adjacent torsion centers `b₀`
(`δ = c`) and `b₀ + 1` (`δ = c - R'`) sum identically to `1`. -/
theorem fejer_adjacent_overlap_weights_sum_eq_one {R' c : ℕ}
    (_hc_lo : 1 ≤ c) (hc_hi : c < R') :
    (1 - (c : ℝ) / (R' : ℝ)) + (1 - (((R' - c : ℕ) : ℝ) / (R' : ℝ))) = 1 := by
  have hR'r : (R' : ℝ) ≠ 0 := by
    have h0 : 0 < R' := by omega
    exact_mod_cast h0.ne'
  rw [Nat.cast_sub hc_hi.le]
  apply mul_right_cancel₀ hR'r
  rw [add_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hR'r, div_mul_cancel₀ _ hR'r]
  ring

/-- **Exact `100%` Goldbach recovery by `fejerTorsionMajorArc` at full overlap bandwidth `L = R'`:**
whenever `M - 1 ≤ Q₀ * R'`, setting `L = R'` annihilates every off-target congruent Fejér sum and
recovers `G_u(M)` identically. -/
theorem fejer_torsion_full_bandwidth_eq_goldbach {Q₀ R' M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hM : 2 ≤ M) (hnyq : M - 1 ≤ Q₀ * R') (u : ℕ → ℝ) :
    fejerTorsionMajorArc Q₀ R' R' M u = ((∑ a ∈ Ico 1 M, u a * u (M - a) : ℝ) : ℂ) := by
  have hQ0 : 0 < Q₀ := by omega
  have hR0 : 0 < R' := by omega
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  rw [fejer_torsion_majorArc_eq_congruent_fejer_sum hQ₀ hR' hR' hM u]
  congr 1
  have hoff_zero :
      ∑ n₁ ∈ Ico 1 M,
        ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
          (1 / (R' : ℝ) ^ 2) *
            ‖∑ j ∈ range R',
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 *
            (u n₁ * u n₂) = 0 := by
    refine sum_eq_zero fun n₁ hn₁ => sum_eq_zero fun n₂ hn₂ => ?_
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    obtain ⟨hn₂_ico, hmod_eq, hne_M⟩ := mem_filter.mp hn₂
    obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂_ico
    have hQdvd : (Q₀ : ℤ) ∣ (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) := by
      have hA : ((n₁ + n₂ : ℕ) : ℤ) =
          (Q₀ : ℤ) * (((n₁ + n₂) / Q₀ : ℕ) : ℤ) + (((n₁ + n₂) % Q₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod (n₁ + n₂) Q₀).symm
      have hB : (M : ℤ) = (Q₀ : ℤ) * ((M / Q₀ : ℕ) : ℤ) + ((M % Q₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod M Q₀).symm
      exact ⟨(((n₁ + n₂) / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ),
        by rw [hA, hB, hmod_eq]; ring⟩
    obtain ⟨k, hk⟩ := hQdvd
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      omega
    have hk_lt : |k| < (R' : ℤ) := by
      have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ0
      have hQR_bound : |((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)| < ((Q₀ * R' : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hk, abs_mul, abs_of_pos hQz] at hQR_bound
      have hQRz : ((Q₀ * R' : ℕ) : ℤ) = (Q₀ : ℤ) * (R' : ℤ) := by push_cast; rfl
      rw [hQRz] at hQR_bound
      nlinarith [abs_nonneg k]
    have hcancel_j : ∀ j : ℕ,
        ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) =
          ex ((k : ℝ) * (j : ℝ) / (R' : ℝ)) := fun j => by
      rw [hk]
      congr 1
      push_cast
      rw [mul_assoc, mul_div_mul_left _ _ hQr]
    simp_rw [hcancel_j]
    rw [sum_ex_mul_div hR0 hk_lt, if_neg hk_ne0, norm_zero]
    ring
  rw [hoff_zero, add_zero]

#print axioms bandlimited_minorant_test_pairing_eq
#print axioms disjoint_torsion_minorant_zero_mode_nonpos
#print axioms proper_symmetric_support_iff
#print axioms full_circle_uniform_minorant_pos
#print axioms torsion_window_map_injOn
#print axioms fejer_double_sum_eq_tent_sum
#print axioms fejer_torsion_majorArc_eq_congruent_fejer_sum
#print axioms fejer_torsion_majorArc_ge_goldbach
#print axioms fejer_adjacent_overlap_weights_sum_eq_one
#print axioms fejer_torsion_full_bandwidth_eq_goldbach

end
end GaloisForLFunctions.Goldbach.CircleMethod
