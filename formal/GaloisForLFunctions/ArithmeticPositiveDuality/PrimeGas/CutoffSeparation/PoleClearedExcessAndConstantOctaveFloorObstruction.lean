import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.PoleClearedAbelFloorQuotientAndInnerMassBridge
import GaloisForLFunctions.RHTower.MertensSquareRootOmega
import GaloisForLFunctions.RHTower.Sieve.MoebiusLogarithmicNormalization
import GaloisForLFunctions.ArithmeticProduction.TheLinearMollifierIsTheChebyshevError

/-!
# Pole-Cleared Floor-Quotient Excess Identity, Affine-Annihilating Mertens `Ω±(√x)` Oscillation, and the Universal Constant-Octave Inner-Mass Obstruction

This module establishes the exact nonnegative excess formula for `poleClearedFloorSeries` on the
pole-and-slope-cleared hyperplane, proves an unconditional `Ω±(e^{u / 2})` oscillation law for a
box-integrated multiplicative `(1, 5 / 4, 25 / 16)` affine-annihilating second difference of the
Mertens function, and derives a universal strict `> 1` floor across all constant-first-octave
Möbius completions (including `jetClearedMoebius V`), together with the pole-cleared `μ`-modulated
linear taper survivor:

1. **Exact pole-cleared harmonic log-moment identity and nonnegative excess series
   (`tsum_floorQuotientPrefix_eq_neg_logSum`, `poleClearedFloorSeries_sub_one_eq_tsum_sq`,
   `poleClearedFloorSeries_sub_one_eq_tail_sq_of_moebius_prefix`)**:
   - Whenever `∑_{1 ≤ d ≤ D} c(d) / d = 0`,
     `∑'_{k : ℕ} ((k + 1)⁻¹ - (k + 2)⁻¹) S_{k + 1}(c) = -∑_{1 ≤ d ≤ D} c(d) (log d) / d`.
   - Whenever additionally `-∑_{1 ≤ d ≤ D} c(d) (log d) / d = 1`,
     `poleClearedFloorSeries D c - 1 = ∑'_{k : ℕ} ((k + 1)⁻¹ - (k + 2)⁻¹) (S_{k + 1}(c) - 1)²`,
     collapsing to the `r ≥ 0` (`k > V`) tail whenever `c(d) = μ(d)` on `1 ≤ d ≤ V`.

2. **Box-integrated affine-annihilating Mertens second difference and `Ω±(e^{u / 2})` oscillation
   (`integral_mertensAffineBox_mul_cexp`, `mertensAffineBox_omega_pm_sqrt`)**:
   - With `h = log(5 / 4)` and `δ = log(16 / 15)`, `e^{2 h + δ} = 5 / 3 < 2`, so `M(e^w) = 1`
     across `[0, 2 h + δ]`, giving the exact closed-form Laplace transform
     `∫_{u > 0} D_aff(u) e^{-s u} du = ((e^{δ s} - 1) / s) (((e^{h s} - 1)(e^{h s} - 5 / 4)) / s) (1 / ζ(s) - 1)`
     for `Re s > 1`.
   - Nonvanishing of `(e^{δ ρ} - 1)(e^{h ρ} - 1)(e^{h ρ} - 5 / 4)` at Hardy's critical-line zero
     `ρ = 1 / 2 + i t` (`t > 1`) combined with Landau's continuation theorem yields an
     unconditional `c₀ > 0` with `D_aff(u) > c₀ e^{u / 2}` and `D_aff(u) < -c₀ e^{u / 2}`
     each cofinally as `u → +∞`.

3. **Universal constant-first-octave strict `> 1` floor and pole-cleared linear Möbius survivor
   (`floorQuotientPrefix_sub_one_eq_of_constantFirstOctave`,
   `exists_frequently_constantFirstOctave_floorSeries_ge`,
   `exists_frequently_jetClearedMoebius_floorSeries_ge`,
   `poleClearedLinearMoebius_pole_and_prefix_eq`,
   `tendsto_poleClearedLinearMoebius_logSlope_one`)**:
   - There exists an unconditional `c_* > 0` such that for infinitely many `V : ℕ`, every `D ≥ 2 V`,
     every `α ∈ ℝ`, and every pole-and-slope-cleared `c` with `c(d) = μ(d)` on `1 ≤ d ≤ V` and
     `c(d) = α` on `V < d ≤ 2 V` satisfies `poleClearedFloorSeries D c ≥ 1 + c_*`.
   - Clearing the `s = 1` pole at `d = 1` on `μ(d)(1 - log d / log y)` (`2 ≤ d ≤ y`) cancels all
     non-prime-power squarefree Mertens jumps on `1 ≤ k ≤ y` and has unit asymptotic log-slope.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Complex Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Exact Pole-Cleared Harmonic Log-Moment Identity and Nonnegative Excess Series -/

private lemma summable_and_tsum_telescoping_inv :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)) ∧
    (∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)) = 1 := by
  let w : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k =>
    sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos k))
      (by exact_mod_cast (Nat.le_succ _)))
  have htel : ∀ N : ℕ, (∑ k ∈ Finset.range N, w k) = 1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
    intro N
    induction N with
    | zero => simp [w]
    | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp only [w]; ring
  have hsum : Summable w :=
    summable_of_sum_range_le hw_nn (c := 1) fun N => by
      rw [htel N]
      have : 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, w k) atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hinv0
    rw [sub_zero] at h1
    exact h1.congr fun N => (htel N).symm
  exact ⟨hsum, tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend⟩

private lemma summable_floorQuotientPrefix_linear
    (D : ℕ) {c : ℕ → ℝ} (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0) :
    Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1)) := by
  set B_c : ℝ := ∑ d ∈ Finset.Icc 1 D, |c d|
  have hS_le : ∀ k : ℕ, |floorQuotientPrefix D c (k + 1)| ≤ B_c := fun k => by
    rw [← abelPrefixSum_zero_eq_floorQuotientPrefix]
    exact (abs_abelPrefixSum_le_of_poleSum_eq_zero D hpole).2 0 le_rfl (k + 1)
  refine Summable.of_norm_bounded (summable_and_tsum_telescoping_inv.1.mul_right B_c) fun k => ?_
  have hw_nn : 0 ≤ (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) :=
    sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos k))
      (by exact_mod_cast (Nat.le_succ _)))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
  exact mul_le_mul_of_nonneg_left (hS_le k) hw_nn

private lemma partialSum_floorQuotientPrefix_linear (D : ℕ) (c : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range M,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1)) =
      (∑ m ∈ Finset.Icc 1 M, convolvedWeight D c m / (m : ℝ)) -
        floorQuotientPrefix D c M / ((M + 1 : ℕ) : ℝ) := by
  induction M with
  | zero =>
    have h0 : floorQuotientPrefix D c 0 = 0 := by
      unfold floorQuotientPrefix; simp
    simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : floorQuotientPrefix D c (m + 1) - floorQuotientPrefix D c m =
        convolvedWeight D c (m + 1) := by
      rw [← abelPrefixSum_zero_eq_floorQuotientPrefix, ← abelPrefixSum_zero_eq_floorQuotientPrefix]
      unfold abelPrefixSum
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ← hstep]
    simp only [div_eq_mul_inv]
    ring

private lemma tendsto_harmonicTail_quotient_log (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun M : ℕ => ∑ q ∈ Finset.Icc (M / d + 1) M, (1 / (q : ℝ)))
      atTop (𝓝 (Real.log (d : ℝ))) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [Nat.cast_one, Real.log_one]
    refine tendsto_const_nhds.congr fun M => ?_
    rw [Nat.div_one]
    have hemp : Finset.Icc (M + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    -- Squeeze `|(∑_{M/d + 1 ≤ q ≤ M} 1 / q) - log d| ≤ 2 d / M` for `M ≥ 2 d`.
    have hmaj : Tendsto (fun M : ℕ => 2 * (d : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop (2 * d)] with M hM
    rw [Real.norm_eq_abs]
    set N : ℕ := M / d
    have hN2 : 2 ≤ N := by
      have h1 : (2 * d) / d ≤ M / d := Nat.div_le_div_right hM
      rwa [Nat.mul_div_left 2 hd] at h1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNM : N + 1 ≤ M := by
      have hdiv := Nat.div_add_mod M d
      have hmod := Nat.mod_lt M hd
      have : 2 * N ≤ d * N := Nat.mul_le_mul_right N hd2
      dsimp only [N] at *
      omega
    -- Telescoping log lower and upper bounds via `Real.log_le_sub_one_of_pos`.
    have htel_lo : Real.log (((M + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤
        ∑ q ∈ Finset.Icc (N + 1) M, (1 / (q : ℝ)) := by
      have hpt : ∀ q ∈ Finset.Icc (N + 1) M,
          Real.log ((q + 1 : ℕ) : ℝ) - Real.log (q : ℝ) ≤ 1 / (q : ℝ) := by
        intro q hq
        have hq1 : 1 ≤ q := le_trans (by omega : 1 ≤ N + 1) (Finset.mem_Icc.mp hq).1
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        have hqp_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
        rw [← Real.log_div hqp_pos.ne' hq_pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hqp_pos hq_pos)).trans_eq ?_
        push_cast
        field_simp [hq_pos.ne']
        ring
      have hsum_tel : ∀ K : ℕ, N ≤ K →
          (∑ q ∈ Finset.Icc (N + 1) K, (Real.log ((q + 1 : ℕ) : ℝ) - Real.log (q : ℝ))) =
            Real.log ((K + 1 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base =>
          have hemp : Finset.Icc (N + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty, sub_self]
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          ring
      rw [Real.log_div (Nat.cast_pos.mpr (Nat.succ_pos M)).ne'
        (Nat.cast_pos.mpr (Nat.succ_pos N)).ne', ← hsum_tel M (by omega)]
      exact Finset.sum_le_sum hpt
    have htel_hi : (∑ q ∈ Finset.Icc (N + 1) M, (1 / (q : ℝ))) ≤
        Real.log ((M : ℝ) / (N : ℝ)) := by
      have hpt : ∀ q ∈ Finset.Icc (N + 1) M,
          1 / (q : ℝ) ≤ Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ) := by
        intro q hq
        have hq2 : 2 ≤ q := le_trans (by omega : 2 ≤ N + 1) (Finset.mem_Icc.mp hq).1
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        have hqm_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hqm_pos hq_pos)
        rw [Real.log_div hqm_pos.ne' hq_pos.ne'] at h1
        have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        have halg : ((q - 1 : ℕ) : ℝ) / (q : ℝ) - 1 = -(1 / (q : ℝ)) := by
          rw [hcast]; field_simp [hq_pos.ne']; ring
        rw [halg] at h1
        linarith
      have hsum_tel : ∀ K : ℕ, N ≤ K →
          (∑ q ∈ Finset.Icc (N + 1) K, (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ))) =
            Real.log (K : ℝ) - Real.log (N : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base =>
          have hemp : Finset.Icc (N + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty, sub_self]
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
          ring
      rw [Real.log_div hM_pos.ne' hN_pos.ne', ← hsum_tel M (by omega)]
      exact Finset.sum_le_sum hpt
    -- Compare both log ratios with `log d ± 2 d / M`.
    have hdN_le : (d : ℝ) * (N : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.mul_div_le M d
    have hM_lt : (M : ℝ) < (d : ℝ) * ((N + 1 : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod M d
      have hmod := Nat.mod_lt M hd
      have : M < d * (N + 1) := by dsimp only [N]; rw [mul_add, mul_one]; omega
      exact_mod_cast this
    have hinv_N_le : 1 / (N : ℝ) ≤ 2 * (d : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hM_pos, one_mul]
      have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith [show (2 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN2]
      nlinarith
    have hup_err : Real.log ((M : ℝ) / (N : ℝ)) - Real.log (d : ℝ) ≤ 2 * (d : ℝ) / (M : ℝ) := by
      rw [← Real.log_div (div_pos hM_pos hN_pos).ne' hd_pos.ne']
      have hrat : (M : ℝ) / (N : ℝ) / (d : ℝ) ≤ 1 + 1 / (N : ℝ) := by
        rw [div_div, div_le_iff₀ (mul_pos hN_pos hd_pos)]
        have : (1 + 1 / (N : ℝ)) * ((N : ℝ) * (d : ℝ)) = (d : ℝ) * ((N + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hN_pos.ne']
        linarith
      calc Real.log ((M : ℝ) / (N : ℝ) / (d : ℝ))
          ≤ Real.log (1 + 1 / (N : ℝ)) :=
            Real.log_le_log (div_pos (div_pos hM_pos hN_pos) hd_pos) hrat
        _ ≤ (1 + 1 / (N : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (N : ℝ) := by ring
        _ ≤ 2 * (d : ℝ) / (M : ℝ) := hinv_N_le
    have hlo_err : -(2 * (d : ℝ) / (M : ℝ)) ≤
        Real.log (((M + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) - Real.log (d : ℝ) := by
      have hMp_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
      have hNp_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      rw [← Real.log_div (div_pos hMp_pos hNp_pos).ne' hd_pos.ne']
      have hN1_ge3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ N + 1)
      have hrat_ge : 1 - 1 / ((N + 1 : ℕ) : ℝ) ≤
          ((M + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) / (d : ℝ) := by
        rw [div_div, le_div_iff₀ (mul_pos hNp_pos hd_pos)]
        have : (1 - 1 / ((N + 1 : ℕ) : ℝ)) * (((N + 1 : ℕ) : ℝ) * (d : ℝ)) = (d : ℝ) * (N : ℝ) := by
          push_cast; field_simp [hNp_pos.ne']; ring
        rw [this]
        have hM_le_Mp : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ M)
        linarith
      have h1m_pos : 0 < 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
        have : 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hN1_ge3
        linarith
      have hlog_inv : Real.log ((1 - 1 / ((N + 1 : ℕ) : ℝ))⁻¹) ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
        refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)).trans ?_
        have hden_ge : (1 : ℝ) / 2 ≤ 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          have : 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hN1_ge3
          linarith
        have h1 : (1 - 1 / ((N + 1 : ℕ) : ℝ))⁻¹ - 1 =
            (1 / ((N + 1 : ℕ) : ℝ)) / (1 - 1 / ((N + 1 : ℕ) : ℝ)) := by
          rw [eq_div_iff h1m_pos.ne', sub_mul, inv_mul_cancel₀ h1m_pos.ne', one_mul]; ring
        rw [h1, div_le_iff₀ h1m_pos]
        have hnum_nn : 0 ≤ 2 / ((N + 1 : ℕ) : ℝ) := by positivity
        calc 1 / ((N + 1 : ℕ) : ℝ)
            = (2 / ((N + 1 : ℕ) : ℝ)) * (1 / 2) := by ring
          _ ≤ (2 / ((N + 1 : ℕ) : ℝ)) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hden_ge hnum_nn
      rw [Real.log_inv] at hlog_inv
      have h2Np_le : 2 / ((N + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff₀ hNp_pos hM_pos]
        linarith
      have hlog_mono := Real.log_le_log h1m_pos hrat_ge
      linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- **Linear harmonic log-moment identity on the pole-cleared hyperplane (`∑_{d=1}^D c(d) / d = 0`):**
`∑'_{k : ℕ} ((k + 1)⁻¹ - (k + 2)⁻¹) (floorQuotientPrefix D c (k + 1)) = -∑_{1 ≤ d ≤ D} c(d) (log d) / d`. -/
theorem tsum_floorQuotientPrefix_eq_neg_logSum
    (D : ℕ) {c : ℕ → ℝ} (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0) :
    (∑' k : ℕ,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1)) =
      -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) := by
  have hsum := summable_floorQuotientPrefix_linear D hpole
  -- Boundary term `floorQuotientPrefix D c M / (M + 1) → 0`.
  set B_c : ℝ := ∑ d ∈ Finset.Icc 1 D, |c d|
  have hbnd0 : Tendsto (fun M : ℕ => floorQuotientPrefix D c M / ((M + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun M : ℕ => B_c / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun M => ?_) hmaj
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (a := ((M + 1 : ℕ) : ℝ)) (Nat.cast_pos.mpr (Nat.succ_pos M))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← abelPrefixSum_zero_eq_floorQuotientPrefix]
    exact (abs_abelPrefixSum_le_of_poleSum_eq_zero D hpole).2 0 le_rfl M
  -- Rewrite `∑_{m=1}^M convolvedWeight D c m / m` via `abelPrefixSum_eq_sum_quotients` and `hpole`.
  have hconv_eq : ∀ M : ℕ,
      (∑ m ∈ Finset.Icc 1 M, convolvedWeight D c m / (m : ℝ)) =
        -(∑ d ∈ Finset.Icc 1 D, (c d / (d : ℝ)) *
            (∑ q ∈ Finset.Icc (M / d + 1) M, (1 / (q : ℝ)))) := by
    intro M
    have h1 : (∑ m ∈ Finset.Icc 1 M, convolvedWeight D c m / (m : ℝ)) =
        abelPrefixSum D c 1 M := by
      unfold abelPrefixSum
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, abelPrefixSum_eq_sum_quotients]
    have h2 : (∑ d ∈ Finset.Icc 1 D, c d * (d : ℝ) ^ (-(1 : ℝ)) *
          ∑ q ∈ Finset.Icc 1 (M / d), (q : ℝ) ^ (-(1 : ℝ))) =
        ∑ d ∈ Finset.Icc 1 D, (c d / (d : ℝ)) *
          ∑ q ∈ Finset.Icc 1 (M / d), (1 / (q : ℝ)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl fun q _ => by rw [Real.rpow_neg_one, one_div]
    rw [h2]
    have hzero_sub :
        (∑ d ∈ Finset.Icc 1 D, (c d / (d : ℝ)) * ∑ q ∈ Finset.Icc 1 M, (1 / (q : ℝ))) = 0 := by
      rw [← Finset.sum_mul, hpole, zero_mul]
    rw [← sub_zero (∑ d ∈ Finset.Icc 1 D, _), ← hzero_sub, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 (M / d) ∪ Finset.Icc (M / d + 1) M := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_union]
      have h0 : 0 ≤ M / d := Nat.zero_le (M / d)
      have h1 : M / d ≤ M := Nat.div_le_self M d
      omega
    have hdisj : Disjoint (Finset.Icc 1 (M / d)) (Finset.Icc (M / d + 1) M) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  have hmain_tend : Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.Icc 1 M, convolvedWeight D c m / (m : ℝ))
      atTop (𝓝 (-(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)))) := by
    have hsum_tend : Tendsto
        (fun M : ℕ => ∑ d ∈ Finset.Icc 1 D, (c d / (d : ℝ)) *
            (∑ q ∈ Finset.Icc (M / d + 1) M, (1 / (q : ℝ))))
        atTop (𝓝 (∑ d ∈ Finset.Icc 1 D, (c d / (d : ℝ)) * Real.log (d : ℝ))) :=
      tendsto_finsetSum _ fun d hd =>
        (tendsto_harmonicTail_quotient_log d (Finset.mem_Icc.mp hd).1).const_mul _
    have hneg := hsum_tend.neg
    have htarget : -(∑ d ∈ Finset.Icc 1 D, (c d / (d : ℝ)) * Real.log (d : ℝ)) =
        -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) := by
      congr 1; exact Finset.sum_congr rfl fun d _ => by ring
    rw [htarget] at hneg
    exact hneg.congr fun M => (hconv_eq M).symm
  have htot := hmain_tend.sub hbnd0
  rw [sub_zero] at htot
  have htot' : Tendsto
      (fun M : ℕ => ∑ k ∈ Finset.range M,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1))
      atTop (𝓝 (-(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)))) :=
    htot.congr fun M => (partialSum_floorQuotientPrefix_linear D c M).symm
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htot'

/-- **Exact nonnegative floor-quotient excess series on the pole-and-slope-cleared hyperplane:**
whenever `∑_{1 ≤ d ≤ D} c(d) / d = 0` and `-∑_{1 ≤ d ≤ D} c(d) (log d) / d = 1`,
`poleClearedFloorSeries D c - 1 = ∑'_{k : ℕ} ((k + 1)⁻¹ - (k + 2)⁻¹) (floorQuotientPrefix D c (k + 1) - 1)²`. -/
theorem poleClearedFloorSeries_sub_one_eq_tsum_sq
    (D : ℕ) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0)
    (hslope : -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1) :
    Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
        (floorQuotientPrefix D c (k + 1) - 1) ^ 2) ∧
    poleClearedFloorSeries D c - 1 =
      ∑' k : ℕ,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (k + 1) - 1) ^ 2 := by
  obtain ⟨hsum_sq_abel, _, _⟩ := tendsto_poissonAbelEnergy_of_poleSum_eq_zero D hpole le_rfl
  have hf2 : Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2) :=
    hsum_sq_abel.congr fun k => by rw [abelPrefixSum_zero_eq_floorQuotientPrefix]
  have hf1 : Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1)) :=
    summable_floorQuotientPrefix_linear D hpole
  obtain ⟨hw, hw_eq⟩ := summable_and_tsum_telescoping_inv
  have hpt : ∀ k : ℕ,
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (k + 1) - 1) ^ 2 =
        ((((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2 -
          2 * ((((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1))) +
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) := fun _ => by ring
  have hsum_excess : Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
        (floorQuotientPrefix D c (k + 1) - 1) ^ 2) :=
    ((hf2.sub (hf1.mul_left 2)).add hw).congr fun k => (hpt k).symm
  refine ⟨hsum_excess, ?_⟩
  have htsum_eq :
      (∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (k + 1) - 1) ^ 2) =
        poleClearedFloorSeries D c - 1 := by
    simp_rw [hpt]
    rw [(hf2.sub (hf1.mul_left 2)).tsum_add hw, hf2.tsum_sub (hf1.mul_left 2),
      tsum_mul_left, tsum_floorQuotientPrefix_eq_neg_logSum D hpole, hslope, hw_eq]
    unfold poleClearedFloorSeries
    ring
  exact htsum_eq.symm

/-- **Post-cutoff `k > V` nonnegative excess series for `[1, V]` Möbius completions (`1 ≤ V ≤ D`):**
when `c(d) = μ(d)` for all `1 ≤ d ≤ V`, the head `1 ≤ k ≤ V` vanishes termwise in
`poleClearedFloorSeries_sub_one_eq_tsum_sq`, isolating `poleClearedFloorSeries D c - 1` cleanly in
the `r ≥ 0` (`k = V + r + 1`) square series. -/
theorem poleClearedFloorSeries_sub_one_eq_tail_sq_of_moebius_prefix
    {V D : ℕ} (hV : 1 ≤ V) (hVD : V ≤ D) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0)
    (hslope : -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1)
    (hmoeb : ∀ d : ℕ, 1 ≤ d → d ≤ V → c d = (ArithmeticFunction.moebius d : ℝ)) :
    Summable (fun r : ℕ =>
      (((V + r + 1 : ℕ) : ℝ)⁻¹ - ((V + r + 2 : ℕ) : ℝ)⁻¹) *
        (floorQuotientPrefix D c (V + r + 1) - 1) ^ 2) ∧
    poleClearedFloorSeries D c - 1 =
      ∑' r : ℕ,
        (((V + r + 1 : ℕ) : ℝ)⁻¹ - ((V + r + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (V + r + 1) - 1) ^ 2 := by
  obtain ⟨hsum_all, heq_all⟩ := poleClearedFloorSeries_sub_one_eq_tsum_sq D hpole hslope
  have hSk_one := (poleClearedFloorSeries_eq_head_add_tail_of_moebius_prefix hV hVD hpole hmoeb).1
  have hsum_shift : Summable (fun r : ℕ =>
      (((V + r + 1 : ℕ) : ℝ)⁻¹ - ((V + r + 2 : ℕ) : ℝ)⁻¹) *
        (floorQuotientPrefix D c (V + r + 1) - 1) ^ 2) :=
    ((summable_nat_add_iff V).mpr hsum_all).congr fun r => by
      rw [show r + V + 1 = V + r + 1 by omega, show r + V + 2 = V + r + 2 by omega]
  refine ⟨hsum_shift, ?_⟩
  rw [heq_all, ← hsum_all.sum_add_tsum_nat_add V]
  have hhead0 :
      (∑ k ∈ Finset.range V,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (k + 1) - 1) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkV : k + 1 ≤ V := Finset.mem_range.mp hk
    rw [hSk_one (k + 1) (Nat.succ_pos k) hkV, sub_self, zero_pow two_ne_zero, mul_zero]
  rw [hhead0, zero_add]
  exact tsum_congr fun r => by
    rw [show r + V + 1 = V + r + 1 by omega, show r + V + 2 = V + r + 2 by omega]

/-! ### Part 2: Box-Integrated Affine-Annihilating Mertens Second Difference and `Ω±(e^{u / 2})` Oscillation -/

/-- Multiplicative step `h = log(5 / 4) > 0` of the `(1, 5 / 4, 25 / 16)` affine annihilator. -/
def affineStepH : ℝ := Real.log (5 / 4)

/-- Box-integration width `δ = log(16 / 15) > 0` satisfying `e^{2 h + δ} = 5 / 3 < 2`. -/
def affineBoxWidth : ℝ := Real.log (16 / 15)

/-- Affine-annihilating second difference
`M_aff(x) = (5 / 4) M(x) - (9 / 4) M((5 / 4) x) + M((25 / 16) x)` of `mertensFunctionReal`. -/
def mertensAffineDiff (x : ℝ) : ℝ :=
  (5 / 4) * _root_.RHTower.mertensFunctionReal x -
    (9 / 4) * _root_.RHTower.mertensFunctionReal ((5 / 4) * x) +
    _root_.RHTower.mertensFunctionReal ((25 / 16) * x)

/-- Box-integrated logarithmic Mertens affine annihilator
`D_aff(u) = ∫_{v ∈ (0, log(16 / 15)]} M_aff(e^{u + v}) dv`. -/
def mertensAffineBox (u : ℝ) : ℝ :=
  ∫ v in Set.Ioc (0 : ℝ) affineBoxWidth, mertensAffineDiff (Real.exp (u + v))

/-- Mellin/Laplace multiplier `((e^{δ z} - 1) / z) · (((e^{h z} - 1)(e^{h z} - 5 / 4)) / z)` of `mertensAffineBox`. -/
def affineLaplaceMultiplier (z : ℂ) : ℂ :=
  ((Complex.exp ((affineBoxWidth : ℂ) * z) - 1) / z) *
    (((Complex.exp ((affineStepH : ℂ) * z) - 1) *
        (Complex.exp ((affineStepH : ℂ) * z) - (5 / 4 : ℂ))) / z)

private lemma affineStepH_pos : 0 < affineStepH :=
  Real.log_pos (by norm_num)

private lemma affineBoxWidth_pos : 0 < affineBoxWidth :=
  Real.log_pos (by norm_num)

private lemma affineBoxWidth_le_one_div_fifteen : affineBoxWidth ≤ 1 / 15 := by
  unfold affineBoxWidth
  refine (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq ?_
  norm_num

private lemma affineBoxWidth_ge_one_div_sixteen : 1 / 16 ≤ affineBoxWidth := by
  unfold affineBoxWidth
  have h1 : Real.log (15 / 16 : ℝ) ≤ (15 / 16 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (16 / 15 : ℝ) = -Real.log (15 / 16 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  linarith

private lemma measurable_mertensAffineDiff : Measurable mertensAffineDiff := by
  unfold mertensAffineDiff
  exact ((measurable_const.mul _root_.RHTower.measurable_mertensFunctionReal).sub
    (measurable_const.mul (_root_.RHTower.measurable_mertensFunctionReal.comp
      (measurable_const.mul measurable_id)))).add
    (_root_.RHTower.measurable_mertensFunctionReal.comp (measurable_const.mul measurable_id))

private lemma measurable_mertensAffineBox : Measurable mertensAffineBox := by
  have hf : Measurable (fun p : ℝ × ℝ => mertensAffineDiff (Real.exp (p.1 + p.2))) :=
    measurable_mertensAffineDiff.comp (Real.measurable_exp.comp (measurable_fst.add measurable_snd))
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (0 : ℝ) affineBoxWidth))).measurable

private lemma abs_mertensAffineDiff_le {x : ℝ} (hx : 0 ≤ x) :
    |mertensAffineDiff x| ≤ 6 * x := by
  unfold mertensAffineDiff
  have h1 : |_root_.RHTower.mertensFunctionReal x| ≤ x :=
    (_root_.RHTower.abs_mertensFunctionReal_le x).trans (Nat.floor_le hx)
  have h2 : |_root_.RHTower.mertensFunctionReal ((5 / 4) * x)| ≤ (5 / 4) * x :=
    (_root_.RHTower.abs_mertensFunctionReal_le _).trans (Nat.floor_le (by positivity))
  have h3 : |_root_.RHTower.mertensFunctionReal ((25 / 16) * x)| ≤ (25 / 16) * x :=
    (_root_.RHTower.abs_mertensFunctionReal_le _).trans (Nat.floor_le (by positivity))
  have ht1 := abs_add_le
    ((5 / 4) * _root_.RHTower.mertensFunctionReal x -
      (9 / 4) * _root_.RHTower.mertensFunctionReal ((5 / 4) * x))
    (_root_.RHTower.mertensFunctionReal ((25 / 16) * x))
  have ht2 := abs_sub
    ((5 / 4) * _root_.RHTower.mertensFunctionReal x)
    ((9 / 4) * _root_.RHTower.mertensFunctionReal ((5 / 4) * x))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)] at ht2
  linarith

private lemma abs_mertensAffineBox_le (u : ℝ) :
    |mertensAffineBox u| ≤ Real.exp u := by
  unfold mertensAffineBox
  have hδ_pos := affineBoxWidth_pos
  have hbound : ∀ v ∈ Set.Ioc (0 : ℝ) affineBoxWidth,
      ‖mertensAffineDiff (Real.exp (u + v))‖ ≤ (96 / 15 : ℝ) * Real.exp u := by
    intro v hv
    rw [Real.norm_eq_abs]
    have hexp_v : Real.exp v ≤ 16 / 15 := by
      calc Real.exp v ≤ Real.exp affineBoxWidth := Real.exp_le_exp.mpr hv.2
        _ = 16 / 15 := Real.exp_log (by norm_num)
    calc |mertensAffineDiff (Real.exp (u + v))|
        ≤ 6 * Real.exp (u + v) := abs_mertensAffineDiff_le (Real.exp_pos _).le
      _ = 6 * (Real.exp u * Real.exp v) := by rw [Real.exp_add]
      _ ≤ 6 * (Real.exp u * (16 / 15)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_v (Real.exp_pos u).le) (by norm_num)
      _ = (96 / 15 : ℝ) * Real.exp u := by ring
  have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (s := Set.Ioc (0 : ℝ) affineBoxWidth)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hbound
  rw [Real.norm_eq_abs, MeasureTheory.Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hδ_pos.le] at hnorm
  have hδ_le := affineBoxWidth_le_one_div_fifteen
  have hE := Real.exp_pos u
  nlinarith

/-- Shifted logarithmic Mellin identity for `M(e^{u + a})` when `0 ≤ a` and `e^a ≤ 5 / 3 < 2`:
since `M(e^w) = 1` across `w ∈ (0, a]`, shifting `u ↦ u + a` yields
`∫_{u > 0} M(e^{u + a}) e^{-s u} du = e^{a s} / (s ζ(s)) - (e^{a s} - 1) / s` for `Re s > 1`. -/
private lemma integral_shifted_mertens_exp_mul_cexp
    {a : ℝ} (ha0 : 0 ≤ a) (ha_hi : Real.exp a ≤ 5 / 3) {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Set.Ioi (0 : ℝ),
        (_root_.RHTower.mertensFunctionReal (Real.exp (u + a)) : ℂ) *
          Complex.exp (-s * (u : ℂ))) =
      Complex.exp ((a : ℂ) * s) / (s * riemannZeta s) -
        (Complex.exp ((a : ℂ) * s) - 1) / s := by
  have hs0 : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; linarith
  -- Translation identity `∫_{u > 0} F (u + a) = ∫_{w > a} F w` via `integral_add_right_eq_self`.
  have hshift : ∀ F : ℝ → ℂ,
      (∫ u in Set.Ioi (0 : ℝ), F (u + a)) = ∫ w in Set.Ioi a, F w := by
    intro F
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self (fun w => (Set.Ioi a).indicator F w) a]
    congr 1; ext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : a < u + a))]
    · rw [Set.indicator_of_notMem (by simpa using hu),
        Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith)]
  let G : ℝ → ℂ := fun w =>
    (_root_.RHTower.mertensFunctionReal (Real.exp w) : ℂ) * Complex.exp (-s * (w : ℂ))
  let H : ℝ → ℂ := fun w => Complex.exp (-s * (w : ℂ))
  have hH_cont : Continuous H :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hH_int : IntegrableOn H (Set.Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 hs0).mono' hH_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u =>
        le_of_eq (GaloisForLFunctions.RHTower.norm_cexp_neg_mul s u))
  have hG_int : IntegrableOn G (Set.Ioi (0 : ℝ)) := by
    have hmaj : IntegrableOn (fun u : ℝ => Real.exp (-(s.re - 1) * u)) (Set.Ioi (0 : ℝ)) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    refine hmaj.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp
        (_root_.RHTower.measurable_mertensFunctionReal.comp Real.measurable_exp)).aestronglyMeasurable.mul
        hH_cont.aestronglyMeasurable)
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u _
      dsimp only [G, H]
      rw [norm_mul, GaloisForLFunctions.RHTower.norm_cexp_neg_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc |_root_.RHTower.mertensFunctionReal (Real.exp u)| * Real.exp (-s.re * u)
          ≤ Real.exp u * Real.exp (-s.re * u) :=
            mul_le_mul_of_nonneg_right (_root_.RHTower.abs_mertensFunctionReal_exp_le u)
              (Real.exp_pos _).le
        _ = Real.exp (-(s.re - 1) * u) := by rw [← Real.exp_add]; ring_nf
  -- Split `Ioi 0 = Ioc 0 a ∪ Ioi a`.
  have hsplit_a : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
    ext w; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hw => le_or_gt w a |>.imp_left fun hwa => ⟨hw, hwa⟩,
      fun h => h.elim (fun h1 => h1.1) (fun h2 => lt_of_le_of_lt ha0 h2)⟩
  have hdisj_a : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) := by
    rw [Set.disjoint_left]; intro w hw1 hw2; exact not_lt.mpr hw1.2 hw2
  -- On `w ∈ Ioc 0 a`, `1 < e^w ≤ e^a ≤ 5 / 3 < 2`, so `M(e^w) = 1` and `G w = H w`.
  have hGH_on : ∀ w ∈ Set.Ioc (0 : ℝ) a, G w = H w := by
    intro w hw
    dsimp only [G, H]
    have hfl1 : ⌊Real.exp w⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (Real.exp_pos w).le]
      have h1 : (1 : ℝ) ≤ Real.exp w := Real.one_le_exp hw.1.le
      have h2 : Real.exp w ≤ 5 / 3 := (Real.exp_le_exp.mpr hw.2).trans ha_hi
      exact ⟨by exact_mod_cast h1, by norm_num; linarith⟩
    have hM1 : _root_.RHTower.mertensFunctionReal (Real.exp w) = 1 := by
      unfold _root_.RHTower.mertensFunctionReal
      rw [hfl1]; simp
    rw [hM1, Complex.ofReal_one, one_mul]
  -- Evaluate `∫_{w ∈ Ioc 0 a} H w = (1 - e^{-a s}) / s` by subtracting `∫_{w > a} H w` from `∫_{w > 0} H w`.
  have hH_Ioi_a : (∫ w in Set.Ioi a, H w) = Complex.exp (-s * (a : ℂ)) * (1 / s) := by
    rw [← hshift H]
    have hpt : ∀ u : ℝ, H (u + a) = Complex.exp (-s * (a : ℂ)) * H u := fun u => by
      dsimp only [H]; push_cast; rw [← Complex.exp_add]; congr 1; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      _root_.RHTower.integral_cexp_neg_mul_Ioi hs0]
  have hH_Ioc : (∫ w in Set.Ioc (0 : ℝ) a, H w) = (1 - Complex.exp (-s * (a : ℂ))) / s := by
    have htot := _root_.RHTower.integral_cexp_neg_mul_Ioi hs0
    change (∫ w in Set.Ioi (0 : ℝ), H w) = 1 / s at htot
    have h1 : IntegrableOn H (Set.Ioc 0 a) :=
      hH_int.mono_set fun w hw => by rw [hsplit_a]; exact Or.inl hw
    have h2 : IntegrableOn H (Set.Ioi a) :=
      hH_int.mono_set fun w hw => by rw [hsplit_a]; exact Or.inr hw
    rw [hsplit_a, MeasureTheory.setIntegral_union hdisj_a measurableSet_Ioi h1 h2,
      hH_Ioi_a] at htot
    have : (∫ w in Set.Ioc (0 : ℝ) a, H w) = 1 / s - Complex.exp (-s * (a : ℂ)) * (1 / s) := by
      linear_combination htot
    rw [this]; ring
  -- Now evaluate `∫_{w > a} G w = 1 / (s * ζ(s)) - (1 - e^{-a s}) / s` and multiply by `e^{a s}`.
  have hG_Ioi_a : (∫ w in Set.Ioi a, G w) =
      1 / (s * riemannZeta s) - (1 - Complex.exp (-s * (a : ℂ))) / s := by
    have htot := _root_.RHTower.integral_mertensFunctionReal_exp_mul_cexp hs
    change (∫ w in Set.Ioi (0 : ℝ), G w) = 1 / (s * riemannZeta s) at htot
    have h1 : IntegrableOn G (Set.Ioc 0 a) :=
      hG_int.mono_set fun w hw => by rw [hsplit_a]; exact Or.inl hw
    have h2 : IntegrableOn G (Set.Ioi a) :=
      hG_int.mono_set fun w hw => by rw [hsplit_a]; exact Or.inr hw
    rw [hsplit_a, MeasureTheory.setIntegral_union hdisj_a measurableSet_Ioi h1 h2,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hGH_on, hH_Ioc] at htot
    linear_combination htot
  have hpull : ∀ u : ℝ,
      (_root_.RHTower.mertensFunctionReal (Real.exp (u + a)) : ℂ) *
          Complex.exp (-s * (u : ℂ)) =
        Complex.exp ((a : ℂ) * s) * G (u + a) := fun u => by
    dsimp only [G]
    push_cast
    rw [mul_left_comm (Complex.exp ((a : ℂ) * s)), ← Complex.exp_add]
    congr 2; ring
  simp_rw [hpull]
  rw [MeasureTheory.integral_const_mul, hshift G, hG_Ioi_a]
  have hexp_cancel : Complex.exp ((a : ℂ) * s) * Complex.exp (-s * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add, show (a : ℂ) * s + -s * (a : ℂ) = 0 by ring, Complex.exp_zero]
  calc Complex.exp ((a : ℂ) * s) *
          (1 / (s * riemannZeta s) - (1 - Complex.exp (-s * (a : ℂ))) / s)
      = Complex.exp ((a : ℂ) * s) / (s * riemannZeta s) -
          (Complex.exp ((a : ℂ) * s) -
            Complex.exp ((a : ℂ) * s) * Complex.exp (-s * (a : ℂ))) / s := by ring
    _ = _ := by rw [hexp_cancel]

/-- **Exact closed-form Laplace transform of `mertensAffineBox` on `Re s > 1`:**
`∫_{u > 0} D_aff(u) e^{-s u} du = affineLaplaceMultiplier s * (1 / ζ(s) - 1)`. -/
theorem integral_mertensAffineBox_mul_cexp {s : ℂ} (hs : 1 < s.re) :
    (∫ u in Set.Ioi (0 : ℝ),
        (mertensAffineBox u : ℂ) * Complex.exp (-s * (u : ℂ))) =
      affineLaplaceMultiplier s * (1 / riemannZeta s - 1) := by
  have hs0 : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; linarith
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hδ_pos := affineBoxWidth_pos
  -- Fubini swap on `(u, v) ∈ Ioi 0 × Ioc 0 affineBoxWidth`.
  let F : ℝ → ℝ → ℂ := fun u v =>
    (mertensAffineDiff (Real.exp (u + v)) : ℂ) * Complex.exp (-s * (u : ℂ))
  have hbox_cexp : ∀ u : ℝ,
      (mertensAffineBox u : ℂ) * Complex.exp (-s * (u : ℂ)) =
        ∫ v in Set.Ioc (0 : ℝ) affineBoxWidth, F u v := fun u => by
    unfold mertensAffineBox
    rw [← integral_complex_ofReal, ← MeasureTheory.integral_mul_const]
  simp_rw [hbox_cexp]
  have hF_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) affineBoxWidth))) := by
    have hg1 : Integrable (fun u : ℝ => (12 : ℝ) * Real.exp (-(s.re - 1) * u))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul 12
    have hg2 : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Set.Ioc (0 : ℝ) affineBoxWidth)) := by
      rw [← IntegrableOn, integrableOn_const_iff, Real.volume_Ioc]
      exact Or.inr ENNReal.ofReal_lt_top
    have hmaj := hg1.mul_prod hg2
    have hF_meas : Measurable (Function.uncurry F) :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_mertensAffineDiff.comp
          (Real.measurable_exp.comp (measurable_fst.add measurable_snd)))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable
    refine hmaj.mono' hF_meas.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    dsimp only [Function.uncurry, F, Pi.mul_apply]
    rw [norm_mul, GaloisForLFunctions.RHTower.norm_cexp_neg_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
    have hexp_v : Real.exp p.2 ≤ 2 := by
      calc Real.exp p.2 ≤ Real.exp affineBoxWidth := Real.exp_le_exp.mpr hp.2.2
        _ = 16 / 15 := Real.exp_log (by norm_num)
        _ ≤ 2 := by norm_num
    calc |mertensAffineDiff (Real.exp (p.1 + p.2))| * Real.exp (-s.re * p.1)
        ≤ (6 * Real.exp (p.1 + p.2)) * Real.exp (-s.re * p.1) :=
          mul_le_mul_of_nonneg_right (abs_mertensAffineDiff_le (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = 6 * Real.exp p.2 * (Real.exp p.1 * Real.exp (-s.re * p.1)) := by
          rw [Real.exp_add]; ring
      _ ≤ 6 * 2 * (Real.exp p.1 * Real.exp (-s.re * p.1)) := by
          have := mul_pos (Real.exp_pos p.1) (Real.exp_pos (-s.re * p.1))
          nlinarith
      _ = 12 * Real.exp (-(s.re - 1) * p.1) := by rw [← Real.exp_add]; ring_nf
  rw [MeasureTheory.integral_integral_swap hF_prod]
  -- Evaluate the inner `u`-integral for each `v ∈ (0, affineBoxWidth]`.
  have hinner : ∀ v ∈ Set.Ioc (0 : ℝ) affineBoxWidth,
      (∫ u in Set.Ioi (0 : ℝ), F u v) =
        Complex.exp ((v : ℂ) * s) *
          ((((Complex.exp ((affineStepH : ℂ) * s) - 1) *
              (Complex.exp ((affineStepH : ℂ) * s) - (5 / 4 : ℂ))) / s) *
            (1 / riemannZeta s - 1)) := by
    intro v hv
    have hv0 : 0 ≤ v := hv.1.le
    have hhv0 : 0 ≤ affineStepH + v := add_nonneg affineStepH_pos.le hv0
    have h2hv0 : 0 ≤ 2 * affineStepH + v := by linarith [affineStepH_pos]
    have hexp_2hd : Real.exp (2 * affineStepH + affineBoxWidth) = 5 / 3 := by
      unfold affineStepH affineBoxWidth
      rw [Real.exp_add, show 2 * Real.log (5 / 4) = Real.log (5 / 4) + Real.log (5 / 4) by ring,
        Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      norm_num
    have hexp_v_hi : Real.exp v ≤ 5 / 3 := by
      calc Real.exp v ≤ Real.exp (2 * affineStepH + affineBoxWidth) :=
            Real.exp_le_exp.mpr (by linarith [affineStepH_pos, hv.2])
        _ = 5 / 3 := hexp_2hd
    have hexp_hv_hi : Real.exp (affineStepH + v) ≤ 5 / 3 := by
      calc Real.exp (affineStepH + v) ≤ Real.exp (2 * affineStepH + affineBoxWidth) :=
            Real.exp_le_exp.mpr (by linarith [affineStepH_pos, hv.2])
        _ = 5 / 3 := hexp_2hd
    have hexp_2hv_hi : Real.exp (2 * affineStepH + v) ≤ 5 / 3 := by
      calc Real.exp (2 * affineStepH + v) ≤ Real.exp (2 * affineStepH + affineBoxWidth) :=
            Real.exp_le_exp.mpr (by linarith [hv.2])
        _ = 5 / 3 := hexp_2hd
    -- Rewrite `(5/4) e^{u + v} = e^{u + (h + v)}` and `(25/16) e^{u + v} = e^{u + (2 h + v)}`.
    have hscale1 : ∀ u : ℝ, (5 / 4 : ℝ) * Real.exp (u + v) = Real.exp (u + (affineStepH + v)) := by
      intro u; unfold affineStepH
      rw [show u + (Real.log (5 / 4) + v) = Real.log (5 / 4) + (u + v) by ring,
        Real.exp_add (Real.log (5 / 4)) (u + v), Real.exp_log (by norm_num)]
    have hscale2 : ∀ u : ℝ,
        (25 / 16 : ℝ) * Real.exp (u + v) = Real.exp (u + (2 * affineStepH + v)) := by
      intro u; unfold affineStepH
      rw [show u + (2 * Real.log (5 / 4) + v) =
          Real.log (5 / 4) + (Real.log (5 / 4) + (u + v)) by ring,
        Real.exp_add (Real.log (5 / 4)) _, Real.exp_add (Real.log (5 / 4)) (u + v),
        Real.exp_log (by norm_num)]
      ring
    have hF_split : ∀ u : ℝ, F u v =
        ((5 / 4 : ℂ) * ((_root_.RHTower.mertensFunctionReal (Real.exp (u + v)) : ℂ) *
            Complex.exp (-s * (u : ℂ))) -
          (9 / 4 : ℂ) * ((_root_.RHTower.mertensFunctionReal
            (Real.exp (u + (affineStepH + v))) : ℂ) * Complex.exp (-s * (u : ℂ)))) +
          ((_root_.RHTower.mertensFunctionReal
            (Real.exp (u + (2 * affineStepH + v))) : ℂ) * Complex.exp (-s * (u : ℂ))) := by
      intro u
      dsimp only [F, mertensAffineDiff]
      rw [hscale1 u, hscale2 u]
      push_cast; ring
    have hint_a : ∀ a : ℝ, IntegrableOn
        (fun u : ℝ => (_root_.RHTower.mertensFunctionReal (Real.exp (u + a)) : ℂ) *
          Complex.exp (-s * (u : ℂ))) (Set.Ioi (0 : ℝ)) := by
      intro a
      have hmaj : IntegrableOn
          (fun u : ℝ => Real.exp a * Real.exp (-(s.re - 1) * u)) (Set.Ioi (0 : ℝ)) :=
        (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul (Real.exp a)
      refine hmaj.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          (_root_.RHTower.measurable_mertensFunctionReal.comp
            (Real.measurable_exp.comp (measurable_id.add measurable_const)))).aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u _
        rw [norm_mul, GaloisForLFunctions.RHTower.norm_cexp_neg_mul, Complex.norm_real,
          Real.norm_eq_abs]
        calc |_root_.RHTower.mertensFunctionReal (Real.exp (u + a))| * Real.exp (-s.re * u)
            ≤ Real.exp (u + a) * Real.exp (-s.re * u) :=
              mul_le_mul_of_nonneg_right
                (_root_.RHTower.abs_mertensFunctionReal_exp_le (u + a)) (Real.exp_pos _).le
          _ = Real.exp a * Real.exp (-(s.re - 1) * u) := by
              rw [Real.exp_add, mul_comm (Real.exp u), mul_assoc, ← Real.exp_add]; ring_nf
    have i1 : IntegrableOn
        (fun u : ℝ => (5 / 4 : ℂ) *
          ((_root_.RHTower.mertensFunctionReal (Real.exp (u + v)) : ℂ) *
            Complex.exp (-s * (u : ℂ)))) (Set.Ioi 0) := (hint_a v).const_mul (5 / 4 : ℂ)
    have i2 : IntegrableOn
        (fun u : ℝ => (9 / 4 : ℂ) *
          ((_root_.RHTower.mertensFunctionReal (Real.exp (u + (affineStepH + v))) : ℂ) *
            Complex.exp (-s * (u : ℂ)))) (Set.Ioi 0) :=
      (hint_a (affineStepH + v)).const_mul (9 / 4 : ℂ)
    have i12 : IntegrableOn
        (fun u : ℝ =>
          (5 / 4 : ℂ) * ((_root_.RHTower.mertensFunctionReal (Real.exp (u + v)) : ℂ) *
              Complex.exp (-s * (u : ℂ))) -
            (9 / 4 : ℂ) * ((_root_.RHTower.mertensFunctionReal
              (Real.exp (u + (affineStepH + v))) : ℂ) * Complex.exp (-s * (u : ℂ))))
        (Set.Ioi 0) := i1.sub i2
    have i3 := hint_a (2 * affineStepH + v)
    simp_rw [hF_split]
    rw [MeasureTheory.integral_add i12 i3, MeasureTheory.integral_sub i1 i2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_shifted_mertens_exp_mul_cexp hv0 hexp_v_hi hs,
      integral_shifted_mertens_exp_mul_cexp hhv0 hexp_hv_hi hs,
      integral_shifted_mertens_exp_mul_cexp h2hv0 hexp_2hv_hi hs]
    have he1 : Complex.exp (((affineStepH + v : ℝ) : ℂ) * s) =
        Complex.exp ((v : ℂ) * s) * Complex.exp ((affineStepH : ℂ) * s) := by
      push_cast; rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (((2 * affineStepH + v : ℝ) : ℂ) * s) =
        Complex.exp ((v : ℂ) * s) *
          (Complex.exp ((affineStepH : ℂ) * s) * Complex.exp ((affineStepH : ℂ) * s)) := by
      push_cast; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [he1, he2]
    field_simp [hs_ne, hζ_ne]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
    MeasureTheory.integral_mul_const]
  -- Evaluate `∫_{v ∈ Ioc 0 affineBoxWidth} e^{v s} dv = (e^{δ s} - 1) / s`.
  have hv_eval :
      (∫ v in Set.Ioc (0 : ℝ) affineBoxWidth, Complex.exp ((v : ℂ) * s)) =
        (Complex.exp ((affineBoxWidth : ℂ) * s) - 1) / s := by
    rw [← intervalIntegral.integral_of_le hδ_pos.le]
    have hci : IntervalIntegrable (fun v : ℝ => Complex.exp ((v : ℂ) * s)) volume
        0 affineBoxWidth :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable _ _
    have hd_v : ∀ v ∈ Set.uIcc (0 : ℝ) affineBoxWidth,
        HasDerivAt (fun w : ℝ => Complex.exp ((w : ℂ) * s) / s)
          (Complex.exp ((v : ℂ) * s)) v := by
      intro v _
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ) * s) (1 * s) v :=
        (hasDerivAt_id v).ofReal_comp.mul_const s
      exact (h1.cexp.div_const s).congr_deriv (by field_simp [hs_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hci,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    ring
  rw [hv_eval]
  unfold affineLaplaceMultiplier
  ring

/-- Clipped nonnegative density `ε e^{u / 2} - η D_aff(u) + K` for Landau's Laplace continuation. -/
private def affineBoxDensity (η ε K : ℝ) (u : ℝ) : NNReal :=
  Real.toNNReal (ε * Real.exp (u / 2) - η * mertensAffineBox u + K)

private def affineBoxMeasure (η ε K : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun u => (affineBoxDensity η ε K u : ENNReal))

private def affineBoxKernel (z : ℂ) : ℂ :=
  affineLaplaceMultiplier z *
    (((z - 1) - _root_.RHTower.zetaResidueUnit z) / _root_.RHTower.zetaResidueUnit z)

private def affineBoxContinuation (η ε K : ℝ) (z : ℂ) : ℂ :=
  ε / (z - 1 / 2) + K / z - η * affineBoxKernel z

private lemma measurable_affineBoxDensity (η ε K : ℝ) :
    Measurable (affineBoxDensity η ε K) := by
  unfold affineBoxDensity
  refine Measurable.real_toNNReal ?_
  refine Measurable.add (Measurable.sub ?_ ?_) measurable_const
  · exact measurable_const.mul (Real.measurable_exp.comp (measurable_id.div_const 2))
  · exact measurable_const.mul measurable_mertensAffineBox

private lemma analyticAt_affineLaplaceMultiplier {z : ℂ} (hz0 : z ≠ 0) :
    AnalyticAt ℂ affineLaplaceMultiplier z := by
  have hd : DifferentiableOn ℂ affineLaplaceMultiplier ({0}ᶜ) := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    unfold affineLaplaceMultiplier
    have he_δ : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((affineBoxWidth : ℂ) * u) - 1) w :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp.sub (differentiableAt_const _)
    have he_h1 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((affineStepH : ℂ) * u) - 1) w :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp.sub (differentiableAt_const _)
    have he_h2 : DifferentiableAt ℂ
        (fun u : ℂ => Complex.exp ((affineStepH : ℂ) * u) - (5 / 4 : ℂ)) w :=
      ((differentiableAt_const _).mul differentiableAt_id).cexp.sub (differentiableAt_const _)
    exact ((he_δ.div differentiableAt_id hw0).mul
      ((he_h1.mul he_h2).div differentiableAt_id hw0)).differentiableWithinAt
  exact (hd.analyticOnNhd isOpen_compl_singleton) z hz0

private lemma analyticAt_affineBoxContinuation (η ε K : ℝ) {z : ℂ}
    (hzh : z ≠ 1 / 2) (hz0 : z ≠ 0) (hz : _root_.RHTower.zetaResidueUnit z ≠ 0) :
    AnalyticAt ℂ (affineBoxContinuation η ε K) z := by
  unfold affineBoxContinuation affineBoxKernel
  have hker : AnalyticAt ℂ
      (fun w => affineLaplaceMultiplier w *
        (((w - 1) - _root_.RHTower.zetaResidueUnit w) / _root_.RHTower.zetaResidueUnit w)) z :=
    (analyticAt_affineLaplaceMultiplier hz0).mul
      (((analyticAt_id.sub analyticAt_const).sub
        (_root_.RHTower.analyticAt_zetaResidueUnit z)).div
        (_root_.RHTower.analyticAt_zetaResidueUnit z) hz)
  exact ((analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hzh)).add
    (analyticAt_const.div analyticAt_id hz0)).sub (analyticAt_const.mul hker)

private lemma affineLaplaceMultiplier_ne_zero_of_re_half {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    affineLaplaceMultiplier ρ ≠ 0 := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hρ; norm_num at hρ
  have hre_δ : ((affineBoxWidth : ℂ) * ρ).re = affineBoxWidth / 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hρ]; ring
  have hre_h : ((affineStepH : ℂ) * ρ).re = affineStepH / 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hρ]; ring
  have hf1 : Complex.exp ((affineBoxWidth : ℂ) * ρ) - 1 ≠ 0 := by
    intro h
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    rw [Complex.norm_exp, hre_δ, norm_one] at hnorm
    have : 1 < Real.exp (affineBoxWidth / 2) :=
      Real.one_lt_exp_iff.mpr (half_pos affineBoxWidth_pos)
    linarith
  have hf2 : Complex.exp ((affineStepH : ℂ) * ρ) - 1 ≠ 0 := by
    intro h
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    rw [Complex.norm_exp, hre_h, norm_one] at hnorm
    have : 1 < Real.exp (affineStepH / 2) :=
      Real.one_lt_exp_iff.mpr (half_pos affineStepH_pos)
    linarith
  have hf3 : Complex.exp ((affineStepH : ℂ) * ρ) - (5 / 4 : ℂ) ≠ 0 := by
    intro h
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    have hn54 : ‖(5 / 4 : ℂ)‖ = 5 / 4 := by norm_num
    rw [Complex.norm_exp, hre_h, hn54] at hnorm
    have hlt : Real.exp (affineStepH / 2) < 5 / 4 := by
      calc Real.exp (affineStepH / 2) < Real.exp affineStepH :=
            Real.exp_lt_exp.mpr (half_lt_self affineStepH_pos)
        _ = 5 / 4 := Real.exp_log (by norm_num)
    linarith
  unfold affineLaplaceMultiplier
  exact mul_ne_zero (div_ne_zero hf1 hρ0) (div_ne_zero (mul_ne_zero hf2 hf3) hρ0)

/-- **Unconditional `Ω±(e^{u / 2})` oscillation of `mertensAffineBox`:**
there exists an unconditional constant `c₀ > 0` such that `D_aff(u) > c₀ e^{u / 2}` for
arbitrarily large `u` and `D_aff(u) < -c₀ e^{u / 2}` for arbitrarily large `u`. -/
theorem mertensAffineBox_omega_pm_sqrt :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (∃ᶠ u : ℝ in atTop, c₀ * Real.exp (u / 2) < mertensAffineBox u) ∧
      (∃ᶠ u : ℝ in atTop, mertensAffineBox u < -(c₀ * Real.exp (u / 2))) := by
  -- One-sided contradiction lemma for `η ∈ {-1, 1}` against any critical-line zero `ρ`.
  have honeSided : ∀ {η ε' K : ℝ}, |η| = 1 → 0 ≤ ε' → 0 ≤ K →
      (∀ u : ℝ, 0 < u → η * mertensAffineBox u ≤ ε' * Real.exp (u / 2) + K) →
      ∀ {ρ : ℂ}, ρ.re = 1 / 2 → ρ.im ≠ 0 → _root_.RHTower.zetaResidueUnit ρ = 0 →
      ∀ {m : ℕ} {G : ℂ → ℂ}, AnalyticAt ℂ G ρ → G ρ ≠ 0 →
      (∀ᶠ z in 𝓝 ρ, _root_.RHTower.zetaResidueUnit z = (z - ρ) ^ m • G z) →
      ‖affineLaplaceMultiplier ρ * (ρ - 1)‖ / ‖G ρ‖ ≤ ε' := by
    intro η ε' K hη hε' hK hg ρ hρre hρim hρ0 m G hGan hG0 hfac
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exfalso; have := hfac.self_of_nhds
        rw [pow_zero, one_smul, hρ0] at this; exact hG0 this.symm
      · exact h
    have hρ1 : ρ ≠ 1 := fun h => by rw [h, Complex.one_re] at hρre; norm_num at hρre
    set F₀ : ℝ := ‖affineLaplaceMultiplier ρ * (ρ - 1)‖ / ‖G ρ‖
    have hF₀_pos : 0 < F₀ :=
      div_pos (norm_pos_iff.mpr (mul_ne_zero (affineLaplaceMultiplier_ne_zero_of_re_half hρre)
        (sub_ne_zero.mpr hρ1))) (norm_pos_iff.mpr hG0)
    -- Show `m = 1 ∧ F₀ ≤ ε` for every `ε > ε'`.
    have hfor_eps : ∀ ε : ℝ, ε' < ε → F₀ ≤ ε := by
      intro ε hεε'
      have hε0 : 0 ≤ ε := le_trans hε' hεε'.le
      let ν : Measure ℝ := affineBoxMeasure η ε K
      have hdens_coe : ∀ {u : ℝ}, 0 < u →
          (affineBoxDensity η ε K u : ℝ) = ε * Real.exp (u / 2) - η * mertensAffineBox u + K := by
        intro u hu
        unfold affineBoxDensity
        have := hg u hu; have := Real.exp_pos (u / 2)
        exact Real.coe_toNNReal _ (by nlinarith)
      have hdens_le : ∀ {u : ℝ}, 0 < u →
          (affineBoxDensity η ε K u : ℝ) ≤ (ε + K + 1) * Real.exp u := by
        intro u hu
        unfold affineBoxDensity; rw [Real.coe_toNNReal']
        have h1 : Real.exp (u / 2) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        have h2 : |η * mertensAffineBox u| ≤ Real.exp u := by
          rw [abs_mul, hη, one_mul]; exact abs_mertensAffineBox_le u
        have h3 := neg_abs_le (η * mertensAffineBox u)
        have h4 : 1 ≤ Real.exp u := Real.one_le_exp hu.le
        have hE := Real.exp_pos u
        exact max_le (by nlinarith) (by positivity)
      -- Abscissa of `ν` equals `1 / 2`.
      have hmass_fin : ∀ {σ : ℝ}, 1 < σ → GaloisForLFunctions.RHTower.laplaceMass ν σ ≠ ⊤ := by
        intro σ hσ
        unfold GaloisForLFunctions.RHTower.laplaceMass ν affineBoxMeasure
        have hg_m : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-σ * u))) := by measurability
        rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_self, lintegral_withDensity_eq_lintegral_mul _
            (measurable_affineBoxDensity η ε K).coe_nnreal_ennreal hg_m]
        refine ne_top_of_le_ne_top
          (_root_.RHTower.integrableOn_exp_majorant (C := ε + K + 1) hσ).lintegral_lt_top.ne ?_
        refine lintegral_mono_ae ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hdens_le hu) (Real.exp_pos _).le)
      have hmass_top : ∀ {σ : ℝ}, σ ≤ 1 / 2 → GaloisForLFunctions.RHTower.laplaceMass ν σ = ⊤ := by
        intro σ hσ
        unfold GaloisForLFunctions.RHTower.laplaceMass ν affineBoxMeasure
        have hg_m : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-σ * u))) := by measurability
        rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_self, lintegral_withDensity_eq_lintegral_mul _
            (measurable_affineBoxDensity η ε K).coe_nnreal_ennreal hg_m, eq_top_iff]
        have hδ : 0 < ε - ε' := by linarith
        calc (⊤ : ENNReal) = ENNReal.ofReal (ε - ε') * volume (Set.Ioi (0 : ℝ)) := by
              rw [Real.volume_Ioi, ENNReal.mul_top (by simpa using hδ)]
          _ = ∫⁻ _ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ε - ε') := by rw [setLIntegral_const]
          _ ≤ _ := by
              refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
              simp only [Pi.mul_apply]
              rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
              apply ENNReal.ofReal_le_ofReal
              rw [hdens_coe hu]
              have h1 := hg u hu
              have h2 : 1 ≤ Real.exp (u / 2) * Real.exp (-σ * u) := by
                rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
              have h3 : (ε - ε') * Real.exp (u / 2) ≤
                  ε * Real.exp (u / 2) - η * mertensAffineBox u + K := by linarith
              calc ε - ε' ≤ (ε - ε') * (Real.exp (u / 2) * Real.exp (-σ * u)) :=
                    le_mul_of_one_le_right hδ.le h2
                _ = (ε - ε') * Real.exp (u / 2) * Real.exp (-σ * u) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      -- Complex Laplace transform of `ν` on `Re s > 1`.
      have hCL_eq : ∀ {s : ℂ}, 1 < s.re →
          GaloisForLFunctions.RHTower.complexLaplace ν s = affineBoxContinuation η ε K s := by
        intro s hs
        have hs0 : 0 < s.re := by linarith
        have hsh : 0 < (s - 1 / 2).re := by simp; linarith
        have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; linarith
        have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
        have hcexp : ∀ w : ℂ, Continuous (fun u : ℝ => Complex.exp (-w * (u : ℂ))) := fun w =>
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        have hexpInt : ∀ w : ℂ, 0 < w.re →
            IntegrableOn (fun u : ℝ => Complex.exp (-w * (u : ℂ))) (Set.Ioi 0) := fun w hw =>
          (exp_neg_integrableOn_Ioi 0 hw).mono' (hcexp w).aestronglyMeasurable
            (Filter.Eventually.of_forall fun u =>
              le_of_eq (GaloisForLFunctions.RHTower.norm_cexp_neg_mul _ u))
        have hBint : IntegrableOn
            (fun u : ℝ => (mertensAffineBox u : ℂ) * Complex.exp (-s * (u : ℂ))) (Set.Ioi 0) := by
          refine (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < s.re - 1)).mono' ?_ ?_
          · exact ((Complex.continuous_ofReal.measurable.comp
              measurable_mertensAffineBox).aestronglyMeasurable.mul
              (hcexp s).aestronglyMeasurable)
          · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u _
            rw [norm_mul, GaloisForLFunctions.RHTower.norm_cexp_neg_mul, Complex.norm_real,
              Real.norm_eq_abs]
            calc |mertensAffineBox u| * Real.exp (-s.re * u)
                ≤ Real.exp u * Real.exp (-s.re * u) :=
                  mul_le_mul_of_nonneg_right (abs_mertensAffineBox_le u) (Real.exp_pos _).le
              _ = Real.exp (-(s.re - 1) * u) := by rw [← Real.exp_add]; ring_nf
        unfold GaloisForLFunctions.RHTower.complexLaplace ν affineBoxMeasure
        rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_self, integral_withDensity_eq_integral_smul (measurable_affineBoxDensity η ε K)]
        have hpt : ∀ u ∈ Set.Ioi (0 : ℝ), affineBoxDensity η ε K u • Complex.exp (-s * (u : ℂ)) =
            ((ε : ℂ) * Complex.exp (-(s - 1 / 2) * (u : ℂ)) +
              (K : ℂ) * Complex.exp (-s * (u : ℂ))) -
            (η : ℂ) * ((mertensAffineBox u : ℂ) * Complex.exp (-s * (u : ℂ))) := by
          intro u hu
          rw [NNReal.smul_def, Complex.real_smul, hdens_coe hu]
          push_cast
          rw [show Complex.exp (-(s - 1 / 2) * (u : ℂ)) =
              Complex.exp ((u : ℂ) / 2) * Complex.exp (-s * (u : ℂ)) by
            rw [← Complex.exp_add]; congr 1; ring]
          ring
        have i1 : IntegrableOn
            (fun u : ℝ => (ε : ℂ) * Complex.exp (-(s - 1 / 2) * (u : ℂ))) (Set.Ioi 0) :=
          (hexpInt _ hsh).const_mul _
        have i2 : IntegrableOn
            (fun u : ℝ => (K : ℂ) * Complex.exp (-s * (u : ℂ))) (Set.Ioi 0) :=
          (hexpInt _ hs0).const_mul _
        have i3 : IntegrableOn
            (fun u : ℝ => (η : ℂ) * ((mertensAffineBox u : ℂ) * Complex.exp (-s * (u : ℂ))))
            (Set.Ioi 0) := hBint.const_mul _
        rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub (i1.add i2) i3,
          integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
          _root_.RHTower.integral_cexp_neg_mul_Ioi hsh,
          _root_.RHTower.integral_cexp_neg_mul_Ioi hs0,
          integral_mertensAffineBox_mul_cexp hs]
        unfold affineBoxContinuation affineBoxKernel
        rw [_root_.RHTower.zetaResidueUnit, Function.update_of_ne hs1]
        have hs1_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        field_simp [hs1_sub, hζ_ne]
        ring
      -- Landau's theorem pins `IsAbscissa ν (1 / 2)`.
      set S_ab : Set ℝ := {σ : ℝ | GaloisForLFunctions.RHTower.laplaceMass ν σ ≠ ⊤}
      have hpos_S : ∀ σ ∈ S_ab, 1 / 2 < σ := fun σ hσ => by
        by_contra hle; exact hσ (hmass_top (not_lt.mp hle))
      have hbdd_S : BddBelow S_ab := ⟨1 / 2, fun σ hσ => (hpos_S σ hσ).le⟩
      have h2S : (2 : ℝ) ∈ S_ab := hmass_fin (by norm_num)
      have hne_S : S_ab.Nonempty := ⟨2, h2S⟩
      set c_ab : ℝ := sInf S_ab
      have hc_ab : GaloisForLFunctions.RHTower.IsAbscissa ν c_ab :=
        ⟨fun σ hσ => by
          obtain ⟨σ', hσ'S, hlt⟩ := exists_lt_of_csInf_lt hne_S hσ
          exact ne_top_of_le_ne_top hσ'S
            (GaloisForLFunctions.RHTower.laplaceMass_antitone _ hlt.le),
         fun σ hσ => by
          by_contra h; exact absurd (csInf_le hbdd_S (show σ ∈ S_ab from h)) (not_le.mpr hσ)⟩
      have hac_ge : 1 / 2 ≤ c_ab := le_csInf hne_S fun σ hσ => (hpos_S σ hσ).le
      have hc_le2 : c_ab ≤ 2 := csInf_le hbdd_S h2S
      have habsc : GaloisForLFunctions.RHTower.IsAbscissa ν (1 / 2) := by
        rcases hac_ge.lt_or_eq with hgt | heq
        · exfalso
          have hcpos : 0 < c_ab := by linarith
          have hc0 : (c_ab : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
          have hch : (c_ab : ℂ) ≠ 1 / 2 := fun h => by
            have := congrArg Complex.re h; simp at this; linarith
          have hZ : _root_.RHTower.zetaResidueUnit (c_ab : ℂ) ≠ 0 :=
            _root_.RHTower.zetaResidueUnit_ofReal_ne_zero hcpos
          have hev : ∀ᶠ z in 𝓝 (c_ab : ℂ),
              _root_.RHTower.zetaResidueUnit z ≠ 0 ∧ z ≠ 0 ∧ z ≠ 1 / 2 :=
            ((_root_.RHTower.analyticAt_zetaResidueUnit _).continuousAt.eventually_ne hZ).and
              ((eventually_ne_nhds hc0).and (eventually_ne_nhds hch))
          obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hev
          refine GaloisForLFunctions.RHTower.false_of_analyticAt_abscissa hc_ab hd
            (Φ := affineBoxContinuation η ε K)
            (fun z hz => by
              obtain ⟨h1, h2, h3⟩ := hball hz
              exact analyticAt_affineBoxContinuation η ε K h3 h2 h1) ?_
          intro σ hσc _
          have hV : IsOpen {z : ℂ | c_ab < z.re} := isOpen_lt continuous_const Complex.continuous_re
          have hTdiff : DifferentiableOn ℂ (GaloisForLFunctions.RHTower.complexLaplace ν)
              {z : ℂ | c_ab < z.re} :=
            fun z hz =>
              (GaloisForLFunctions.RHTower.hasDerivAt_complexLaplace hc_ab hz).differentiableAt.differentiableWithinAt
          have hT : AnalyticOnNhd ℝ (fun t : ℝ => GaloisForLFunctions.RHTower.complexLaplace ν (t : ℂ))
              (Set.Ioi c_ab) := fun t ht =>
            (hTdiff.analyticAt (hV.mem_nhds (by simpa using ht))).restrictScalars.comp
              (Complex.ofRealCLM.analyticAt t)
          have hH : AnalyticOnNhd ℝ (fun t : ℝ => affineBoxContinuation η ε K (t : ℂ))
              (Set.Ioi c_ab) := fun t ht => by
            have hth : 1 / 2 < t := lt_trans hgt ht
            have ht0 : 0 < t := by linarith
            refine (analyticAt_affineBoxContinuation η ε K ?_ (by exact_mod_cast ht0.ne')
              (_root_.RHTower.zetaResidueUnit_ofReal_ne_zero ht0)).restrictScalars.comp
              (Complex.ofRealCLM.analyticAt t)
            intro h; have := congrArg Complex.re h; simp at this; linarith
          have h3mem : (3 : ℝ) ∈ Set.Ioi c_ab := by show c_ab < 3; linarith
          have hfg : (fun t : ℝ => GaloisForLFunctions.RHTower.complexLaplace ν (t : ℂ)) =ᶠ[𝓝 (3 : ℝ)]
              (fun t : ℝ => affineBoxContinuation η ε K (t : ℂ)) := by
            refine Filter.eventuallyEq_of_mem
              (Ioo_mem_nhds (by norm_num : (2 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)) fun t ht => ?_
            exact hCL_eq (by simp; linarith [ht.1])
          have hσ_eq := hT.eqOn_of_preconnected_of_eventuallyEq hH isPreconnected_Ioi h3mem hfg
            (show σ ∈ Set.Ioi c_ab from hσc)
          dsimp only at hσ_eq
          rw [← hσ_eq, GaloisForLFunctions.RHTower.complexLaplace_ofReal]
        · rwa [← heq] at hc_ab
      -- Continuation identity on `Re z > 1 / 2`.
      have hcont_id : ∀ {z : ℂ}, 1 / 2 < z.re →
          ((ε : ℂ) / (z - 1 / 2) + (K : ℂ) / z - GaloisForLFunctions.RHTower.complexLaplace ν z) *
            _root_.RHTower.zetaResidueUnit z =
          (η : ℂ) * affineLaplaceMultiplier z * ((z - 1) - _root_.RHTower.zetaResidueUnit z) := by
        intro z hz
        set U : Set ℂ := {w : ℂ | 1 / 2 < w.re}
        have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
        have hne0 : ∀ w ∈ U, w ≠ 0 := fun w hw h => by
          rw [h] at hw; simp [U] at hw; linarith
        have hneh : ∀ w ∈ U, w - 1 / 2 ≠ 0 := fun w hw h => by
          have := congrArg Complex.re h; simp [U] at this hw; linarith
        let LHS : ℂ → ℂ := fun w =>
          ((ε : ℂ) / (w - 1 / 2) + (K : ℂ) / w - GaloisForLFunctions.RHTower.complexLaplace ν w) *
            _root_.RHTower.zetaResidueUnit w
        let RHS : ℂ → ℂ := fun w =>
          (η : ℂ) * affineLaplaceMultiplier w * ((w - 1) - _root_.RHTower.zetaResidueUnit w)
        have hLHS_a : AnalyticOnNhd ℂ LHS U := by
          refine (?_ : DifferentiableOn ℂ LHS U).analyticOnNhd hUo
          intro w hw
          have h1 := (differentiableAt_const (ε : ℂ)).div
            (differentiableAt_id.sub (differentiableAt_const _)) (hneh w hw)
          have h2 := (differentiableAt_const (K : ℂ)).div differentiableAt_id (hne0 w hw)
          have h3 := (GaloisForLFunctions.RHTower.hasDerivAt_complexLaplace habsc hw).differentiableAt
          have h4 := (_root_.RHTower.analyticAt_zetaResidueUnit w).differentiableAt
          exact (((h1.add h2).sub h3).mul h4).differentiableWithinAt
        have hRHS_a : AnalyticOnNhd ℂ RHS U := fun w hw =>
          (analyticAt_const.mul (analyticAt_affineLaplaceMultiplier (hne0 w hw))).mul
            ((analyticAt_id.sub analyticAt_const).sub (_root_.RHTower.analyticAt_zetaResidueUnit w))
        have h2U : (2 : ℂ) ∈ U := by simp [U]; norm_num
        have hev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
          have hw1 : 1 < w.re := hw
          have hw_ne1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw1; linarith
          have hZ : _root_.RHTower.zetaResidueUnit w ≠ 0 := by
            rw [_root_.RHTower.zetaResidueUnit, Function.update_of_ne hw_ne1]
            exact mul_ne_zero (sub_ne_zero.mpr hw_ne1) (riemannZeta_ne_zero_of_one_lt_re hw1)
          dsimp only [LHS, RHS]
          rw [hCL_eq hw1]
          unfold affineBoxContinuation affineBoxKernel
          field_simp [hZ]
          ring
        exact hLHS_a.eqOn_of_preconnected_of_eventuallyEq hRHS_a
          (convex_halfSpace_re_gt _).isPreconnected h2U hev hz
      -- Local limit along `z = ρ + r` as `r ↓ 0^+`.
      set γ : ℝ := |ρ.im|
      have hγ0 : 0 < γ := abs_pos.mpr hρim
      have hKc : ContinuousAt (fun r : ℝ => affineBoxKernel ((1 / 2 + r : ℝ) : ℂ)) 0 := by
        have hh0 : ((1 / 2 + 0 : ℝ) : ℂ) ≠ 0 := by norm_num
        have hZ0 : _root_.RHTower.zetaResidueUnit ((1 / 2 + 0 : ℝ) : ℂ) ≠ 0 :=
          _root_.RHTower.zetaResidueUnit_ofReal_ne_zero (by norm_num)
        have hker_a : AnalyticAt ℂ affineBoxKernel ((1 / 2 + 0 : ℝ) : ℂ) :=
          (analyticAt_affineLaplaceMultiplier hh0).mul
            (((analyticAt_id.sub analyticAt_const).sub
              (_root_.RHTower.analyticAt_zetaResidueUnit _)).div
              (_root_.RHTower.analyticAt_zetaResidueUnit _) hZ0)
        exact ContinuousAt.comp (g := affineBoxKernel)
          (f := fun r : ℝ => ((1 / 2 + r : ℝ) : ℂ)) hker_a.continuousAt (by fun_prop)
      set B_ker : ℝ := ‖affineBoxKernel ((1 / 2 + 0 : ℝ) : ℂ)‖ + 1
      have hKb : ∀ᶠ r in 𝓝 (0 : ℝ), ‖affineBoxKernel ((1 / 2 + r : ℝ) : ℂ)‖ ≤ B_ker :=
        (hKc.norm.eventually (gt_mem_nhds (by dsimp only [B_ker]; linarith))).mono fun _ h => h.le
      have htend : Tendsto (fun r : ℝ => ρ + (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
        have h : Tendsto (fun r : ℝ => ρ + (r : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (ρ + ((0 : ℝ) : ℂ))) :=
          (continuous_const.add Complex.continuous_ofReal).tendsto 0
        simpa using h.mono_left nhdsWithin_le_nhds
      set C_loc : ℝ := (ε + K) / γ + 2 * K + B_ker
      have hev_loc : ∀ᶠ r : ℝ in 𝓝[>] 0,
          ‖affineLaplaceMultiplier (ρ + r) * ((ρ + r - 1) -
              _root_.RHTower.zetaResidueUnit (ρ + r))‖ / ‖G (ρ + r)‖ ≤
            r ^ (m - 1) * (ε + r * C_loc) := by
        filter_upwards [htend.eventually hfac,
          htend.eventually (hGan.continuousAt.eventually_ne hG0),
          self_mem_nhdsWithin, nhdsWithin_le_nhds hKb] with r hr hGr hr0 hKr
        have hr0' : 0 < r := hr0
        set z : ℂ := ρ + (r : ℂ)
        have hzre : z.re = 1 / 2 + r := by simp [z, hρre]
        have hzim : z.im = ρ.im := by simp [z]
        have hzre' : 1 / 2 < z.re := by rw [hzre]; linarith
        -- Bound `laplaceReal ν (1 / 2 + r)` via `hcont_id` at `w = ((1 / 2 + r : ℝ) : ℂ)`.
        have hlap_le : GaloisForLFunctions.RHTower.laplaceReal ν (1 / 2 + r) ≤
            ε / r + 2 * K + B_ker := by
          set w : ℂ := ((1 / 2 + r : ℝ) : ℂ)
          have hwre : 1 / 2 < w.re := by simp [w]; linarith
          have hZw : _root_.RHTower.zetaResidueUnit w ≠ 0 :=
            _root_.RHTower.zetaResidueUnit_ofReal_ne_zero (by linarith)
          have hid_w := hcont_id hwre
          have hCL_w : GaloisForLFunctions.RHTower.complexLaplace ν w =
              (ε : ℂ) / (w - 1 / 2) + (K : ℂ) / w - (η : ℂ) * affineBoxKernel w := by
            have hH_w : (ε : ℂ) / (w - 1 / 2) + (K : ℂ) / w -
                GaloisForLFunctions.RHTower.complexLaplace ν w =
                (η : ℂ) * affineBoxKernel w := by
              unfold affineBoxKernel
              rw [← mul_assoc, ← mul_div_assoc, eq_div_iff hZw]
              exact hid_w
            linear_combination (-1 : ℂ) * hH_w
          have hnn : 0 ≤ GaloisForLFunctions.RHTower.laplaceReal ν (1 / 2 + r) :=
            integral_nonneg fun _ => (Real.exp_pos _).le
          have hnorm_w : GaloisForLFunctions.RHTower.laplaceReal ν (1 / 2 + r) =
              ‖GaloisForLFunctions.RHTower.complexLaplace ν w‖ := by
            rw [GaloisForLFunctions.RHTower.complexLaplace_ofReal, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hnn]
          rw [hnorm_w, hCL_w]
          have hwh : w - 1 / 2 = (r : ℂ) := by dsimp only [w]; push_cast; ring
          have hn1 : ‖(ε : ℂ) / (w - 1 / 2)‖ = ε / r := by
            rw [hwh, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos hr0', abs_of_nonneg hε0]
          have hn2 : ‖(K : ℂ) / w‖ ≤ 2 * K := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 / 2 + r),
              div_le_iff₀ (by linarith)]
            nlinarith
          have hn3 : ‖(η : ℂ) * affineBoxKernel w‖ = ‖affineBoxKernel w‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hη, one_mul]
          have htri1 := norm_sub_le ((ε : ℂ) / (w - 1 / 2) + (K : ℂ) / w)
            ((η : ℂ) * affineBoxKernel w)
          have htri2 := norm_add_le ((ε : ℂ) / (w - 1 / 2)) ((K : ℂ) / w)
          linarith only [htri1, htri2, hn1, hn2, hn3, hKr]
        have hid_z := hcont_id hzre'
        set H_z : ℂ := (ε : ℂ) / (z - 1 / 2) + (K : ℂ) / z -
          GaloisForLFunctions.RHTower.complexLaplace ν z
        have hzr : z - ρ = (r : ℂ) := by dsimp only [z]; ring
        have hid_norm : ‖H_z‖ * (r ^ m * ‖G z‖) =
            ‖affineLaplaceMultiplier z * ((z - 1) - _root_.RHTower.zetaResidueUnit z)‖ := by
          have h1 := hid_z
          conv_lhs at h1 => rw [hr, hzr]
          have hn := congrArg norm h1
          rw [norm_mul, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr0', mul_assoc ((η : ℂ)), norm_mul, Complex.norm_real,
            Real.norm_eq_abs, hη, one_mul] at hn
          exact hn
        have hGz_pos : 0 < ‖G z‖ := norm_pos_iff.mpr hGr
        have hdiv_eq :
            ‖affineLaplaceMultiplier z * ((z - 1) - _root_.RHTower.zetaResidueUnit z)‖ / ‖G z‖ =
              r ^ m * ‖H_z‖ := by
          rw [← hid_norm]; field_simp [hGz_pos.ne']
        have hγle1 : γ ≤ ‖z - 1 / 2‖ := by
          have := Complex.abs_im_le_norm (z - 1 / 2)
          rw [Complex.sub_im, hzim] at this; simpa using this
        have hγle2 : γ ≤ ‖z‖ := by
          have := Complex.abs_im_le_norm z; rwa [hzim] at this
        have hCL_le : ‖GaloisForLFunctions.RHTower.complexLaplace ν z‖ ≤
            GaloisForLFunctions.RHTower.laplaceReal ν (1 / 2 + r) := by
          have := GaloisForLFunctions.RHTower.norm_complexLaplace_le ν z
          rwa [hzre] at this
        have hb1 : ‖(ε : ℂ) / (z - 1 / 2)‖ ≤ ε / γ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
          exact div_le_div_of_nonneg_left hε0 hγ0 hγle1
        have hb2 : ‖(K : ℂ) / z‖ ≤ K / γ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
          exact div_le_div_of_nonneg_left hK hγ0 hγle2
        have hH_le : ‖H_z‖ ≤ ε / γ + K / γ + (ε / r + 2 * K + B_ker) := by
          have hn1 := norm_sub_le ((ε : ℂ) / (z - 1 / 2) + (K : ℂ) / z)
            (GaloisForLFunctions.RHTower.complexLaplace ν z)
          have hn2 := norm_add_le ((ε : ℂ) / (z - 1 / 2)) ((K : ℂ) / z)
          dsimp only [H_z]
          linarith
        have hrH : r * ‖H_z‖ ≤ ε + r * C_loc := by
          have hm_r := mul_le_mul_of_nonneg_left hH_le hr0'.le
          have halg : r * (ε / γ + K / γ + (ε / r + 2 * K + B_ker)) = ε + r * C_loc := by
            dsimp only [C_loc]; field_simp [hr0'.ne', hγ0.ne']; ring
          linarith
        rw [hdiv_eq, show r ^ m = r ^ (m - 1) * r by rw [← pow_succ]; congr 1; omega, mul_assoc]
        exact mul_le_mul_of_nonneg_left hrH (pow_nonneg hr0'.le _)
      -- Pass to `r → 0^+` on `hev_loc`.
      have hρ0_ne : ρ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hρre; norm_num at hρre
      have hFt : Tendsto
          (fun r : ℝ =>
            ‖affineLaplaceMultiplier (ρ + r) *
              ((ρ + r - 1) - _root_.RHTower.zetaResidueUnit (ρ + r))‖ / ‖G (ρ + r)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 F₀) := by
        have hnum : Tendsto
            (fun r : ℝ =>
              ‖affineLaplaceMultiplier (ρ + r) *
                ((ρ + r - 1) - _root_.RHTower.zetaResidueUnit (ρ + r))‖)
            (𝓝[>] (0 : ℝ)) (𝓝 ‖affineLaplaceMultiplier ρ * (ρ - 1)‖) := by
          have h1 := ((analyticAt_affineLaplaceMultiplier hρ0_ne).continuousAt.tendsto.comp htend).mul
            ((htend.sub_const 1).sub
              ((_root_.RHTower.analyticAt_zetaResidueUnit ρ).continuousAt.tendsto.comp htend))
          rw [hρ0, sub_zero] at h1
          exact h1.norm
        have hden : Tendsto (fun r : ℝ => ‖G (ρ + r)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖G ρ‖) :=
          (hGan.continuousAt.tendsto.comp htend).norm
        exact hnum.div hden (norm_pos_iff.mpr hG0).ne'
      rcases Nat.lt_or_ge 1 m with hm2 | hm1_le
      · exfalso
        have hR0 : Tendsto (fun r : ℝ => r ^ (m - 1) * (ε + r * C_loc)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun r : ℝ => r ^ (m - 1) * (ε + r * C_loc)) (𝓝 (0 : ℝ))
              (𝓝 ((0 : ℝ) ^ (m - 1) * (ε + 0 * C_loc))) :=
            ((continuous_pow _).mul
              (continuous_const.add (continuous_id.mul continuous_const))).tendsto 0
          rw [zero_pow (by omega), zero_mul] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        linarith [le_of_tendsto_of_tendsto hFt hR0 hev_loc]
      · have hm_eq1 : m = 1 := le_antisymm hm1_le hm1
        have hRε : Tendsto (fun r : ℝ => r ^ (m - 1) * (ε + r * C_loc)) (𝓝[>] (0 : ℝ)) (𝓝 ε) := by
          have h0 : Tendsto (fun r : ℝ => r ^ (m - 1) * (ε + r * C_loc)) (𝓝 (0 : ℝ))
              (𝓝 ((0 : ℝ) ^ (m - 1) * (ε + 0 * C_loc))) :=
            ((continuous_pow _).mul
              (continuous_const.add (continuous_id.mul continuous_const))).tendsto 0
          rw [hm_eq1, Nat.sub_self, pow_zero, one_mul, zero_mul, add_zero] at h0
          rw [hm_eq1]
          exact h0.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto hFt hRε hev_loc
    exact le_of_forall_pos_lt_add fun δ hδ =>
      (hfor_eps (ε' + δ / 2) (by linarith)).trans_lt (by linarith)
  -- Apply Hardy's theorem (`exists_Xi_zero_gt 1`) to select a critical-line zero `ρ = 1/2 + i t`.
  obtain ⟨t, ht1, ht0⟩ := _root_.RHTower.exists_Xi_zero_gt 1
  set ρ : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hxi : _root_.RHTower.xi ρ = 0 := by
    rw [_root_.RHTower.xi_eq_XiC_comp]
    have e : ((1 / 2 + (t : ℂ) * Complex.I - 1 / 2) * -Complex.I) = (t : ℂ) := by
      ring_nf; simp [Complex.I_sq]
    rw [e, _root_.RHTower.XiC_ofReal, ht0]; simp
  have hρre : ρ.re = 1 / 2 := by simp [ρ]
  have hρim : ρ.im ≠ 0 := by simp [ρ]; linarith
  have hρ1 : ρ ≠ 1 := fun h => by rw [h, Complex.one_re] at hρre; norm_num at hρre
  have hρ0 : _root_.RHTower.zetaResidueUnit ρ = 0 :=
    _root_.RHTower.zetaResidueUnit_eq_zero_of_riemannZeta_eq_zero
      (_root_.RHTower.riemannZeta_eq_zero_iff_xi_or_trivial.mpr (Or.inl hxi))
  have hnot : ¬ ∀ᶠ z in 𝓝 ρ, _root_.RHTower.zetaResidueUnit z = 0 := by
    intro hzero
    have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ => _root_.RHTower.analyticAt_zetaResidueUnit z) isPreconnected_univ (mem_univ ρ) hzero
    have := hall (mem_univ (1 : ℂ)); simp at this
  obtain ⟨m, G, hGan, hG0, hfac⟩ :=
    ((_root_.RHTower.analyticAt_zetaResidueUnit ρ).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot
  set F₀ : ℝ := ‖affineLaplaceMultiplier ρ * (ρ - 1)‖ / ‖G ρ‖
  have hF₀_pos : 0 < F₀ :=
    div_pos (norm_pos_iff.mpr (mul_ne_zero (affineLaplaceMultiplier_ne_zero_of_re_half hρre)
      (sub_ne_zero.mpr hρ1))) (norm_pos_iff.mpr hG0)
  -- Convert an eventual one-sided bound on `u → +∞` into a global `u > 0` bound with constant `K`.
  have hex_global : ∀ {η c : ℝ}, |η| = 1 → 0 ≤ c →
      (∀ᶠ u : ℝ in atTop, η * mertensAffineBox u ≤ c * Real.exp (u / 2)) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 < u → η * mertensAffineBox u ≤ c * Real.exp (u / 2) + K := by
    intro η c hη hc hev
    obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp hev
    refine ⟨Real.exp (max u₀ 0), (Real.exp_pos _).le, fun u hu => ?_⟩
    by_cases hge : u₀ ≤ u
    · have := hu₀ u hge
      have : 0 ≤ Real.exp (max u₀ 0) := (Real.exp_pos _).le
      linarith
    · have hlt : u ≤ max u₀ 0 := le_trans (not_le.mp hge).le (le_max_left u₀ 0)
      have h1 : |η * mertensAffineBox u| ≤ Real.exp (max u₀ 0) := by
        rw [abs_mul, hη, one_mul]
        exact (abs_mertensAffineBox_le u).trans (Real.exp_le_exp.mpr hlt)
      have h2 := le_abs_self (η * mertensAffineBox u)
      have h3 : 0 ≤ c * Real.exp (u / 2) := mul_nonneg hc (Real.exp_pos _).le
      linarith
  refine ⟨F₀ / 2, by positivity, ?_, ?_⟩
  · by_contra hno
    rw [Filter.not_frequently] at hno
    have h' : ∀ᶠ u : ℝ in atTop, (1 : ℝ) * mertensAffineBox u ≤ (F₀ / 2) * Real.exp (u / 2) :=
      hno.mono fun u hu => by rw [one_mul]; exact not_lt.mp hu
    obtain ⟨K, hK, hg⟩ := hex_global (by simp) (by positivity) h'
    have := honeSided (by simp) (by positivity) hK hg hρre hρim hρ0 hGan hG0 hfac
    change F₀ ≤ F₀ / 2 at this
    linarith
  · by_contra hno
    rw [Filter.not_frequently] at hno
    have h' : ∀ᶠ u : ℝ in atTop, (-1 : ℝ) * mertensAffineBox u ≤ (F₀ / 2) * Real.exp (u / 2) :=
      hno.mono fun u hu => by have := not_lt.mp hu; linarith
    obtain ⟨K, hK, hg⟩ := hex_global (by simp) (by positivity) h'
    have := honeSided (by simp) (by positivity) hK hg hρre hρim hρ0 hGan hG0 hfac
    change F₀ ≤ F₀ / 2 at this
    linarith

/-! ### Part 3: Universal Constant-First-Octave Strict `> 1` Floor and Pole-Cleared Linear Möbius Survivor -/

/-- **Exact affine-modulo-Mertens identity on the first post-cutoff octave (`V + 1 ≤ k ≤ 2 V`):**
if `D ≥ 2 V`, `c(d) = μ(d)` for `1 ≤ d ≤ V`, and `c(d) = α` for `V < d ≤ 2 V`, then for every
`k ∈ [V + 1, 2 V]`,
`floorQuotientPrefix D c k - 1 = -(M(k) - M(V)) + α (k - V)`. -/
theorem floorQuotientPrefix_sub_one_eq_of_constantFirstOctave
    {V D k : ℕ} (hVD : 2 * V ≤ D) (hk_lo : V + 1 ≤ k) (hk_hi : k ≤ 2 * V)
    {α : ℝ} {c : ℕ → ℝ}
    (hmoeb : ∀ d : ℕ, 1 ≤ d → d ≤ V → c d = (ArithmeticFunction.moebius d : ℝ))
    (hoct : ∀ d : ℕ, V < d → d ≤ 2 * V → c d = α) :
    floorQuotientPrefix D c k - 1 =
      -(_root_.RHTower.mertensFunctionReal (k : ℝ) -
          _root_.RHTower.mertensFunctionReal (V : ℝ)) +
        α * ((k : ℝ) - (V : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hkD : k ≤ D := le_trans hk_hi hVD
  unfold floorQuotientPrefix
  -- Drop `d > k` where `k / d = 0`.
  have hsplit_kD : Finset.Icc 1 D = Finset.Icc 1 k ∪ Finset.Icc (k + 1) D := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_kD : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) D) := by
    rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit_kD, Finset.sum_union hdisj_kD]
  have htail0 : (∑ d ∈ Finset.Icc (k + 1) D, c d * ((k / d : ℕ) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun d hd => by
      rw [Nat.div_eq_of_lt (by have := (Finset.mem_Icc.mp hd).1; omega), Nat.cast_zero, mul_zero]
  rw [htail0, add_zero]
  -- Split `Icc 1 k = Icc 1 V ∪ Icc (V + 1) k`.
  have hsplit_Vk : Finset.Icc 1 k = Finset.Icc 1 V ∪ Finset.Icc (V + 1) k := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_Vk : Disjoint (Finset.Icc 1 V) (Finset.Icc (V + 1) k) := by
    rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hquot1 : ∀ d ∈ Finset.Icc (V + 1) k, k / d = 1 := by
    intro d hd
    obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
    exact le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
      (Nat.div_pos hd_hi (by omega))
  -- Evaluate `∑_{d=1}^k μ(d) ⌊k / d⌋ = 1`.
  have hfull_moeb : (∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ) * ((k / d : ℕ) : ℝ)) = 1 := by
    change (∑ d ∈ Finset.Icc 1 k,
        GaloisForLFunctions.ArithmeticProduction.sharpCoeff d * ((k / d : ℕ) : ℝ)) = 1
    rw [GaloisForLFunctions.ArithmeticProduction.sum_mul_nat_div _ le_rfl]
    simp_rw [GaloisForLFunctions.ArithmeticProduction.sum_divisors_sharpCoeff]
    exact GaloisForLFunctions.ArithmeticProduction.sum_Icc_ite_eq_one hk1
  have hhead_moeb :
      (∑ d ∈ Finset.Icc 1 V, c d * ((k / d : ℕ) : ℝ)) =
        1 - (_root_.RHTower.mertensFunctionReal (k : ℝ) -
          _root_.RHTower.mertensFunctionReal (V : ℝ)) := by
    have hc_moeb : ∀ d ∈ Finset.Icc 1 V,
        c d * ((k / d : ℕ) : ℝ) = (ArithmeticFunction.moebius d : ℝ) * ((k / d : ℕ) : ℝ) :=
      fun d hd => by
        obtain ⟨hd1, hdV⟩ := Finset.mem_Icc.mp hd
        rw [hmoeb d hd1 hdV]
    rw [Finset.sum_congr rfl hc_moeb]
    rw [hsplit_Vk, Finset.sum_union hdisj_Vk] at hfull_moeb
    have hoct_moeb :
        (∑ d ∈ Finset.Icc (V + 1) k, (ArithmeticFunction.moebius d : ℝ) * ((k / d : ℕ) : ℝ)) =
          _root_.RHTower.mertensFunctionReal (k : ℝ) -
            _root_.RHTower.mertensFunctionReal (V : ℝ) := by
      have hc1 : ∀ d ∈ Finset.Icc (V + 1) k,
          (ArithmeticFunction.moebius d : ℝ) * ((k / d : ℕ) : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) := fun d hd => by
        rw [hquot1 d hd, Nat.cast_one, mul_one]
      rw [Finset.sum_congr rfl hc1]
      unfold _root_.RHTower.mertensFunctionReal
      rw [Nat.floor_natCast, Nat.floor_natCast, hsplit_Vk, Finset.sum_union hdisj_Vk]
      ring
    linarith
  have hoct_c :
      (∑ d ∈ Finset.Icc (V + 1) k, c d * ((k / d : ℕ) : ℝ)) = α * ((k : ℝ) - (V : ℝ)) := by
    have hc_α : ∀ d ∈ Finset.Icc (V + 1) k, c d * ((k / d : ℕ) : ℝ) = α := fun d hd => by
      obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
      rw [hoct d (by omega) (le_trans hd_hi hk_hi), hquot1 d hd, Nat.cast_one, mul_one]
    rw [Finset.sum_congr rfl hc_α, Finset.sum_const, Nat.card_Icc,
      show k + 1 - (V + 1) = k - V by omega, nsmul_eq_mul, Nat.cast_sub (by omega : V ≤ k)]
    ring
  rw [hsplit_Vk, Finset.sum_union hdisj_Vk, hhead_moeb, hoct_c]
  ring

private lemma sq_sum_div_le_mul_sum_sq_div {V : ℕ} (a : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc (V + 1) (2 * V), a k) ^ 2 ≤
      (V : ℝ) * ∑ k ∈ Finset.Icc (V + 1) (2 * V), (a k) ^ 2 := by
  set S : Finset ℕ := Finset.Icc (V + 1) (2 * V)
  have hcard : (S.card : ℝ) = (V : ℝ) := by
    dsimp only [S]
    rw [Nat.card_Icc, show 2 * V + 1 - (V + 1) = V by omega]
  rw [← hcard]
  rcases eq_or_ne S.card 0 with h0 | hne
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      zero_mul, zero_pow two_ne_zero]
  · have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    set μ_bar : ℝ := (∑ k ∈ S, a k) / (S.card : ℝ)
    have hnn : 0 ≤ ∑ k ∈ S, (a k - μ_bar) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ k ∈ S, (a k - μ_bar) ^ 2) =
        (∑ k ∈ S, (a k) ^ 2) - (∑ k ∈ S, a k) ^ 2 / (S.card : ℝ) := by
      have hpt : ∀ k ∈ S, (a k - μ_bar) ^ 2 = (a k) ^ 2 - 2 * μ_bar * a k + μ_bar ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      dsimp only [μ_bar]
      field_simp [hc_pos.ne']
      ring
    rw [hexp, sub_nonneg, div_le_iff₀ hc_pos, mul_comm] at hnn
    exact hnn

private def octaveError (V D : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  if V + 1 ≤ k ∧ k ≤ 2 * V then |floorQuotientPrefix D c k - 1| else 0

private lemma octaveError_of_mem {V D : ℕ} {c : ℕ → ℝ} {k : ℕ}
    (hk : k ∈ Finset.Icc (V + 1) (2 * V)) :
    octaveError V D c k = |floorQuotientPrefix D c k - 1| := by
  unfold octaveError
  exact if_pos (Finset.mem_Icc.mp hk)

private lemma octaveError_of_notMem {V D : ℕ} {c : ℕ → ℝ} {k : ℕ}
    (hk : k ∉ Finset.Icc (V + 1) (2 * V)) :
    octaveError V D c k = 0 := by
  unfold octaveError
  rw [Finset.mem_Icc] at hk
  exact if_neg hk

private theorem integral_octaveError_le_harmonicSum
    {V D : ℕ} (hV1 : 1 ≤ V) (c : ℕ → ℝ) {κ : ℝ} (hκ_pos : 0 < κ) :
    IntegrableOn (fun v : ℝ => octaveError V D c ⌊κ * (V : ℝ) * Real.exp v⌋₊)
      (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) ∧
    (∫ v in Set.Ioc (1 / (V : ℝ)) affineBoxWidth,
        octaveError V D c ⌊κ * (V : ℝ) * Real.exp v⌋₊) ≤
      ∑ k ∈ Finset.Icc (V + 1) (2 * V),
        |floorQuotientPrefix D c k - 1| / (k : ℝ) := by
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  let J_k : ℕ → Set ℝ := fun k =>
    Set.Ico (Real.log ((k : ℝ) / (κ * (V : ℝ))))
      (Real.log (((k + 1 : ℕ) : ℝ) / (κ * (V : ℝ))))
  have hpt_sum : ∀ v : ℝ,
      octaveError V D c ⌊κ * (V : ℝ) * Real.exp v⌋₊ =
        ∑ k ∈ Finset.Icc (V + 1) (2 * V),
          (J_k k).indicator (fun _ => |floorQuotientPrefix D c k - 1|) v := by
    intro v
    have hiff : ∀ k ∈ Finset.Icc (V + 1) (2 * V),
        (⌊κ * (V : ℝ) * Real.exp v⌋₊ = k ↔ v ∈ J_k k) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ V + 1) (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hκV_pos : 0 < κ * (V : ℝ) := mul_pos hκ_pos hV_pos
      rw [Nat.floor_eq_iff (by positivity)]
      dsimp only [J_k]
      rw [Set.mem_Ico, ← div_le_iff₀' hκV_pos, ← div_lt_iff₀' hκV_pos,
        Real.log_le_iff_le_exp (div_pos hk_pos hκV_pos),
        Real.lt_log_iff_exp_lt (div_pos hk1_pos hκV_pos)]
    by_cases hmem : ⌊κ * (V : ℝ) * Real.exp v⌋₊ ∈ Finset.Icc (V + 1) (2 * V)
    · rw [octaveError_of_mem hmem]
      set k₀ : ℕ := ⌊κ * (V : ℝ) * Real.exp v⌋₊
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem ((hiff k₀ hmem).mp rfl)]
      · intro k hk hne
        rw [Set.indicator_of_notMem]
        intro hvk
        exact hne ((hiff k hk).mpr hvk).symm
      · intro hnot; exact absurd hmem hnot
    · rw [octaveError_of_notMem hmem]
      symm
      refine Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem fun hvk => ?_
      have hfk : ⌊κ * (V : ℝ) * Real.exp v⌋₊ = k := (hiff k hk).mpr hvk
      rw [hfk] at hmem
      exact hmem hk
  have hind_int : ∀ k ∈ Finset.Icc (V + 1) (2 * V),
      IntegrableOn ((J_k k).indicator (fun _ => |floorQuotientPrefix D c k - 1|))
        (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) := by
    intro k _
    have hc_int : IntegrableOn (fun _ : ℝ => |floorQuotientPrefix D c k - 1|)
        (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) := by
      rw [integrableOn_const_iff, Real.volume_Ioc]; exact Or.inr ENNReal.ofReal_lt_top
    exact hc_int.indicator measurableSet_Ico
  have hsum_int : IntegrableOn
      (fun v : ℝ => octaveError V D c ⌊κ * (V : ℝ) * Real.exp v⌋₊)
      (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) := by
    rw [show (fun v : ℝ => octaveError V D c ⌊κ * (V : ℝ) * Real.exp v⌋₊) = _ from
      funext hpt_sum]
    exact integrable_finsetSum _ hind_int
  refine ⟨hsum_int, ?_⟩
  simp_rw [hpt_sum]
  rw [MeasureTheory.integral_finsetSum _ hind_int]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ V + 1) (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hκV_pos : 0 < κ * (V : ℝ) := mul_pos hκ_pos hV_pos
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_comm]
  have hmeas_le : (volume (Set.Ioc (1 / (V : ℝ)) affineBoxWidth ∩ J_k k)).toReal ≤
      1 / (k : ℝ) := by
    have hsub : volume (Set.Ioc (1 / (V : ℝ)) affineBoxWidth ∩ J_k k) ≤ volume (J_k k) :=
      measure_mono Set.inter_subset_right
    have hvol_J : volume (J_k k) = ENNReal.ofReal
        (Real.log (((k + 1 : ℕ) : ℝ) / (κ * (V : ℝ))) -
          Real.log ((k : ℝ) / (κ * (V : ℝ)))) := by
      dsimp only [J_k]; exact Real.volume_Ico
    have hdiff_pos : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) / (κ * (V : ℝ))) -
        Real.log ((k : ℝ) / (κ * (V : ℝ))) := by
      refine sub_nonneg.mpr (Real.log_le_log (div_pos hk_pos hκV_pos) ?_)
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ k)) hκV_pos.le
    have htoReal : (volume (Set.Ioc (1 / (V : ℝ)) affineBoxWidth ∩ J_k k)).toReal ≤
        Real.log (((k + 1 : ℕ) : ℝ) / (κ * (V : ℝ))) -
          Real.log ((k : ℝ) / (κ * (V : ℝ))) := by
      rw [hvol_J] at hsub
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub).trans_eq
        (ENNReal.toReal_ofReal hdiff_pos)
    refine htoReal.trans ?_
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [← Real.log_div (div_pos hk1_pos hκV_pos).ne' (div_pos hk_pos hκV_pos).ne',
      div_div_div_cancel_right₀ hκV_pos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)).trans_eq ?_
    push_cast; field_simp [hk_pos.ne']; ring
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hmeas_le (abs_nonneg _)

private theorem constantFirstOctave_floorSeries_ge_of_affineBox_ge
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    {V : ℕ} (hV100 : 100 ≤ V) (hV_sqrt_ge : 96 / c₀ ≤ Real.sqrt (V : ℝ))
    (hbox_logV : (c₀ / 2) * Real.sqrt (V : ℝ) ≤
      ∫ v in Set.Ioc (1 / (V : ℝ)) affineBoxWidth,
        mertensAffineDiff ((V : ℝ) * Real.exp v))
    (D : ℕ) (α : ℝ) (c : ℕ → ℝ) (hVD : 2 * V ≤ D)
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0)
    (hslope : -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1)
    (hmoeb : ∀ d : ℕ, 1 ≤ d → d ≤ V → c d = (ArithmeticFunction.moebius d : ℝ))
    (hoct : ∀ d : ℕ, V < d → d ≤ 2 * V → c d = α) :
    1 + min (2 / 3) (c₀ ^ 2 / 648) ≤ poleClearedFloorSeries D c := by
  have hV1 : 1 ≤ V := by omega
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  obtain ⟨hsum_tail, hexcess_eq⟩ :=
    poleClearedFloorSeries_sub_one_eq_tail_sq_of_moebius_prefix
      hV1 (by omega : V ≤ D) hpole hslope hmoeb
  have hterm_nn : ∀ r : ℕ,
      0 ≤ (((V + r + 1 : ℕ) : ℝ)⁻¹ - ((V + r + 2 : ℕ) : ℝ)⁻¹) *
        (floorQuotientPrefix D c (V + r + 1) - 1) ^ 2 := fun r =>
    mul_nonneg (sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast (Nat.le_succ _)))) (sq_nonneg _)
  by_cases hα3 : 3 < |α|
  · have h2V_id := floorQuotientPrefix_sub_one_eq_of_constantFirstOctave
      hVD (k := 2 * V) (by omega) le_rfl hmoeb hoct
    have hM_diff_le :
        |_root_.RHTower.mertensFunctionReal ((2 * V : ℕ) : ℝ) -
          _root_.RHTower.mertensFunctionReal (V : ℝ)| ≤ (V : ℝ) := by
      unfold _root_.RHTower.mertensFunctionReal
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hsplit : Finset.Icc 1 (2 * V) = Finset.Icc 1 V ∪ Finset.Icc (V + 1) (2 * V) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 V) (Finset.Icc (V + 1) (2 * V)) := by
        rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d ∈ Finset.Icc (V + 1) (2 * V), |((ArithmeticFunction.moebius d : ℤ) : ℝ)|
          ≤ ∑ _d ∈ Finset.Icc (V + 1) (2 * V), (1 : ℝ) :=
            Finset.sum_le_sum fun d _ => by
              rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        _ = (V : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc,
              show 2 * V + 1 - (V + 1) = V by omega, nsmul_eq_mul, mul_one]
    have hS2V_ge : 2 * (V : ℝ) ≤ |floorQuotientPrefix D c (2 * V) - 1| := by
      rw [h2V_id]
      have h2V_sub : ((2 * V : ℕ) : ℝ) - (V : ℝ) = (V : ℝ) := by push_cast; ring
      rw [h2V_sub]
      have htri := abs_sub_abs_le_abs_sub (α * (V : ℝ))
        (_root_.RHTower.mertensFunctionReal ((2 * V : ℕ) : ℝ) -
          _root_.RHTower.mertensFunctionReal (V : ℝ))
      have heq_sub : -(_root_.RHTower.mertensFunctionReal ((2 * V : ℕ) : ℝ) -
          _root_.RHTower.mertensFunctionReal (V : ℝ)) + α * (V : ℝ) =
        α * (V : ℝ) - (_root_.RHTower.mertensFunctionReal ((2 * V : ℕ) : ℝ) -
          _root_.RHTower.mertensFunctionReal (V : ℝ)) := by ring
      rw [heq_sub]
      rw [abs_mul, abs_of_pos hV_pos] at htri
      have hαV : 3 * (V : ℝ) < |α| * (V : ℝ) := mul_lt_mul_of_pos_right hα3 hV_pos
      linarith only [htri, hM_diff_le, hαV]
    have hsingle_le :
        (((2 * V : ℕ) : ℝ)⁻¹ - ((2 * V + 1 : ℕ) : ℝ)⁻¹) *
            (floorQuotientPrefix D c (2 * V) - 1) ^ 2 ≤
          poleClearedFloorSeries D c - 1 := by
      rw [hexcess_eq]
      have h1 := hsum_tail.sum_le_tsum ({V - 1} : Finset ℕ) (fun r _ => hterm_nn r)
      rw [Finset.sum_singleton, show V + (V - 1) + 1 = 2 * V by omega,
        show V + (V - 1) + 2 = 2 * V + 1 by omega] at h1
      exact h1
    have hsingle_ge : (2 : ℝ) / 3 ≤
        (((2 * V : ℕ) : ℝ)⁻¹ - ((2 * V + 1 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (2 * V) - 1) ^ 2 := by
      have hsq_ge : 4 * (V : ℝ) ^ 2 ≤ (floorQuotientPrefix D c (2 * V) - 1) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hS2V_ge 2
        rw [sq_abs] at h1
        have h2 : (2 * (V : ℝ)) ^ 2 = 4 * (V : ℝ) ^ 2 := by ring
        linarith only [h1, h2]
      have h2V_pos : (0 : ℝ) < ((2 * V : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2V1_pos : (0 : ℝ) < ((2 * V + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hw_ge : 1 / (6 * (V : ℝ) ^ 2) ≤
          (((2 * V : ℕ) : ℝ)⁻¹ - ((2 * V + 1 : ℕ) : ℝ)⁻¹) := by
        have hdiff : (((2 * V : ℕ) : ℝ)⁻¹ - ((2 * V + 1 : ℕ) : ℝ)⁻¹) =
            1 / (((2 * V : ℕ) : ℝ) * ((2 * V + 1 : ℕ) : ℝ)) := by
          field_simp [h2V_pos.ne', h2V1_pos.ne']; push_cast; ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hV_one : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV1
        push_cast
        nlinarith only [hV_one]
      calc (2 : ℝ) / 3 = (1 / (6 * (V : ℝ) ^ 2)) * (4 * (V : ℝ) ^ 2) := by
              field_simp [hV_pos.ne']; ring
        _ ≤ _ := mul_le_mul hw_ge hsq_ge (by positivity)
            (sub_nonneg.mpr (inv_anti₀ h2V_pos (by exact_mod_cast (Nat.le_succ _))))
    have hc_le : min (2 / 3) (c₀ ^ 2 / 648) ≤ 2 / 3 := min_le_left _ _
    linarith only [hsingle_le, hsingle_ge, hc_le]
  · have hα_le3 : |α| ≤ 3 := not_lt.mp hα3
    have hinv_lt_δ : 1 / (V : ℝ) < affineBoxWidth := by
      have h1 : 1 / (V : ℝ) ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hV100)
      have h2 := affineBoxWidth_ge_one_div_sixteen
      linarith only [h1, h2]
    have hfloor_mem : ∀ {κ v : ℝ}, 1 ≤ κ → κ ≤ 25 / 16 →
        v ∈ Set.Ioc (1 / (V : ℝ)) affineBoxWidth →
        ⌊κ * (V : ℝ) * Real.exp v⌋₊ ∈ Finset.Icc (V + 1) (2 * V) := by
      intro κ v hκ1 hκ2 hv
      rw [Finset.mem_Icc]
      have hexp_gt_1v : 1 + 1 / (V : ℝ) < Real.exp v := by
        have hv_ne : v ≠ 0 := (lt_trans (by positivity) hv.1).ne'
        have hv1 := hv.1
        have hexp1 := Real.add_one_lt_exp hv_ne
        linarith only [hv1, hexp1]
      have hlo_r : ((V + 1 : ℕ) : ℝ) ≤ κ * (V : ℝ) * Real.exp v := by
        have h1 : (V : ℝ) + 1 < (V : ℝ) * Real.exp v := by
          calc (V : ℝ) + 1 = (V : ℝ) * (1 + 1 / (V : ℝ)) := by field_simp [hV_pos.ne']
            _ < (V : ℝ) * Real.exp v := mul_lt_mul_of_pos_left hexp_gt_1v hV_pos
        have h2 : (V : ℝ) * Real.exp v ≤ κ * (V : ℝ) * Real.exp v := by
          simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right hκ1 (mul_pos hV_pos (Real.exp_pos v)).le
        push_cast
        linarith only [h1, h2]
      have hhi_r : κ * (V : ℝ) * Real.exp v < ((2 * V : ℕ) : ℝ) := by
        have hexp_le : Real.exp v ≤ 16 / 15 :=
          (Real.exp_le_exp.mpr hv.2).trans_eq (Real.exp_log (by norm_num))
        calc κ * (V : ℝ) * Real.exp v
            ≤ (25 / 16 * (V : ℝ)) * (16 / 15) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hκ2 hV_pos.le) hexp_le
                (Real.exp_pos v).le (by positivity)
          _ = (5 / 3) * (V : ℝ) := by ring
          _ < ((2 * V : ℕ) : ℝ) := by push_cast; linarith only [hV_pos]
      exact ⟨Nat.le_floor hlo_r,
        Nat.le_of_lt ((Nat.floor_lt (by positivity)).mpr hhi_r)⟩
    have hfr : ∀ x : ℝ, 0 ≤ x → |α * (x - (⌊x⌋₊ : ℝ))| ≤ 3 := fun x hx => by
      have h0 : 0 ≤ x - (⌊x⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hx)
      have hfl := Nat.lt_floor_add_one x
      have hlt1 : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith only [hfl]
      rw [abs_mul, abs_of_nonneg h0]
      calc |α| * (x - (⌊x⌋₊ : ℝ)) ≤ 3 * 1 :=
            mul_le_mul hα_le3 hlt1 h0 (by norm_num)
        _ = 3 := mul_one 3
    have hpt_aff : ∀ v ∈ Set.Ioc (1 / (V : ℝ)) affineBoxWidth,
        mertensAffineDiff ((V : ℝ) * Real.exp v) ≤
          14 + (5 / 4) * octaveError V D c ⌊(V : ℝ) * Real.exp v⌋₊ +
            (9 / 4) * octaveError V D c ⌊(5 / 4 : ℝ) * (V : ℝ) * Real.exp v⌋₊ +
            octaveError V D c ⌊(25 / 16 : ℝ) * (V : ℝ) * Real.exp v⌋₊ := by
      intro v hv
      have hM_at : ∀ {κ : ℝ}, 1 ≤ κ → κ ≤ 25 / 16 →
          _root_.RHTower.mertensFunctionReal (κ * ((V : ℝ) * Real.exp v)) =
            (_root_.RHTower.mertensFunctionReal (V : ℝ) - α * (V : ℝ) +
                α * (κ * (V : ℝ) * Real.exp v)) -
              α * (κ * (V : ℝ) * Real.exp v - (⌊κ * (V : ℝ) * Real.exp v⌋₊ : ℝ)) -
              (floorQuotientPrefix D c ⌊κ * (V : ℝ) * Real.exp v⌋₊ - 1) := by
        intro κ hκ1 hκ2
        have hmem := hfloor_mem hκ1 hκ2 hv
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hmem
        have hMx : _root_.RHTower.mertensFunctionReal (κ * ((V : ℝ) * Real.exp v)) =
            _root_.RHTower.mertensFunctionReal ((⌊κ * (V : ℝ) * Real.exp v⌋₊ : ℕ) : ℝ) := by
          unfold _root_.RHTower.mertensFunctionReal
          rw [Nat.floor_natCast, ← mul_assoc]
        rw [hMx]
        have hid := floorQuotientPrefix_sub_one_eq_of_constantFirstOctave
          hVD hk_lo hk_hi hmoeb hoct
        linarith only [hid]
      unfold mertensAffineDiff
      have h1 := hM_at (κ := 1) le_rfl (by norm_num)
      rw [one_mul] at h1
      have h2 := hM_at (κ := 5 / 4) (by norm_num) (by norm_num)
      have h3 := hM_at (κ := 25 / 16) (by norm_num) le_rfl
      rw [h1, h2, h3]
      have hb_fr1 := (abs_le.mp (hfr ((V : ℝ) * Real.exp v) (by positivity))).1
      have hb_fr2 := (abs_le.mp (hfr ((5 / 4) * (V : ℝ) * Real.exp v) (by positivity))).2
      have hb_fr3 := (abs_le.mp (hfr ((25 / 16) * (V : ℝ) * Real.exp v) (by positivity))).1
      have hb_e1 : -(floorQuotientPrefix D c ⌊(V : ℝ) * Real.exp v⌋₊ - 1) ≤
          octaveError V D c ⌊(V : ℝ) * Real.exp v⌋₊ := by
        have hm := hfloor_mem (κ := 1) le_rfl (by norm_num) hv
        rw [one_mul] at hm
        rw [octaveError_of_mem hm]; exact neg_le_abs _
      have hb_e2 : floorQuotientPrefix D c ⌊(5 / 4 : ℝ) * (V : ℝ) * Real.exp v⌋₊ - 1 ≤
          octaveError V D c ⌊(5 / 4 : ℝ) * (V : ℝ) * Real.exp v⌋₊ := by
        rw [octaveError_of_mem (hfloor_mem (by norm_num) (by norm_num) hv)]; exact le_abs_self _
      have hb_e3 : -(floorQuotientPrefix D c ⌊(25 / 16 : ℝ) * (V : ℝ) * Real.exp v⌋₊ - 1) ≤
          octaveError V D c ⌊(25 / 16 : ℝ) * (V : ℝ) * Real.exp v⌋₊ := by
        rw [octaveError_of_mem (hfloor_mem (by norm_num) le_rfl hv)]; exact neg_le_abs _
      linarith only [hb_fr1, hb_fr2, hb_fr3, hb_e1, hb_e2, hb_e3]
    obtain ⟨hi1, hle1⟩ := integral_octaveError_le_harmonicSum (D := D) hV1 c one_pos
    simp only [one_mul] at hi1 hle1
    obtain ⟨hi2, hle2⟩ := integral_octaveError_le_harmonicSum (D := D) hV1 c (κ := 5 / 4) (by norm_num)
    obtain ⟨hi3, hle3⟩ := integral_octaveError_le_harmonicSum (D := D) hV1 c (κ := 25 / 16) (by norm_num)
    have hi_const : IntegrableOn (fun _ : ℝ => (14 : ℝ))
        (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) := by
      rw [integrableOn_const_iff, Real.volume_Ioc]; exact Or.inr ENNReal.ofReal_lt_top
    have hi_lhs : IntegrableOn
        (fun v : ℝ => mertensAffineDiff ((V : ℝ) * Real.exp v))
        (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) := by
      have hmaj : IntegrableOn (fun _ : ℝ => 12 * (V : ℝ))
          (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) := by
        rw [integrableOn_const_iff, Real.volume_Ioc]; exact Or.inr ENNReal.ofReal_lt_top
      refine hmaj.mono'
        (measurable_mertensAffineDiff.comp
          (measurable_const.mul Real.measurable_exp)).aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs]
      have hexp_v : Real.exp v ≤ 2 := by
        calc Real.exp v ≤ Real.exp affineBoxWidth := Real.exp_le_exp.mpr hv.2
          _ = 16 / 15 := Real.exp_log (by norm_num)
          _ ≤ 2 := by norm_num
      calc |mertensAffineDiff ((V : ℝ) * Real.exp v)|
          ≤ 6 * ((V : ℝ) * Real.exp v) := abs_mertensAffineDiff_le (by positivity)
        _ ≤ 12 * (V : ℝ) := by nlinarith only [hexp_v, hV_pos]
    have hi_rhs : IntegrableOn
        (fun v : ℝ =>
          14 + (5 / 4) * octaveError V D c ⌊(V : ℝ) * Real.exp v⌋₊ +
            (9 / 4) * octaveError V D c ⌊(5 / 4 : ℝ) * (V : ℝ) * Real.exp v⌋₊ +
            octaveError V D c ⌊(25 / 16 : ℝ) * (V : ℝ) * Real.exp v⌋₊)
        (Set.Ioc (1 / (V : ℝ)) affineBoxWidth) :=
      ((hi_const.add (hi1.const_mul (5 / 4))).add (hi2.const_mul (9 / 4))).add hi3
    have hint_mono := MeasureTheory.setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioc hpt_aff
    rw [MeasureTheory.integral_add
        ((hi_const.add (hi1.const_mul _)).add (hi2.const_mul _)) hi3,
      MeasureTheory.integral_add (hi_const.add (hi1.const_mul _)) (hi2.const_mul _),
      MeasureTheory.integral_add hi_const (hi1.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hinv_lt_δ.le)] at hint_mono
    have h14_le1 : (affineBoxWidth - 1 / (V : ℝ)) * 14 ≤ 1 := by
      have hδ_le := affineBoxWidth_le_one_div_fifteen
      have hinv_nn : 0 ≤ 1 / (V : ℝ) := by positivity
      linarith only [hδ_le, hinv_nn]
    set S_harm : ℝ :=
      ∑ k ∈ Finset.Icc (V + 1) (2 * V), |floorQuotientPrefix D c k - 1| / (k : ℝ)
    have hc0_sqrt_ge96 : 96 ≤ c₀ * Real.sqrt (V : ℝ) := by
      have := mul_le_mul_of_nonneg_left hV_sqrt_ge hc₀_pos.le
      rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at this
    have hSharm_ge : (c₀ / 4) * Real.sqrt (V : ℝ) ≤ (9 / 2) * S_harm := by
      change _ ≤ (9 / 2) * ∑ k ∈ Finset.Icc (V + 1) (2 * V),
        |floorQuotientPrefix D c k - 1| / (k : ℝ)
      linarith only [hbox_logV, hint_mono, h14_le1, hle1, hle2, hle3, hc0_sqrt_ge96]
    have hCS := sq_sum_div_le_mul_sum_sq_div (V := V)
      (fun k => |floorQuotientPrefix D c k - 1| / (k : ℝ))
    change S_harm ^ 2 ≤
        (V : ℝ) * ∑ k ∈ Finset.Icc (V + 1) (2 * V),
          (|floorQuotientPrefix D c k - 1| / (k : ℝ)) ^ 2 at hCS
    have hsum_sq_le_excess :
        (∑ k ∈ Finset.Icc (V + 1) (2 * V),
          (|floorQuotientPrefix D c k - 1| / (k : ℝ)) ^ 2) ≤
        2 * (poleClearedFloorSeries D c - 1) := by
      have hpt_k : ∀ k ∈ Finset.Icc (V + 1) (2 * V),
          (|floorQuotientPrefix D c k - 1| / (k : ℝ)) ^ 2 ≤
            2 * ((((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) *
              (floorQuotientPrefix D c k - 1) ^ 2)) := by
        intro k hk
        have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ V + 1) (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        rw [div_pow, sq_abs, div_eq_mul_one_div]
        have hinv_le : 1 / (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
          have hdiff : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ =
              1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            field_simp [hk_pos.ne', hk1_pos.ne']; push_cast; ring
          rw [hdiff, show (2 : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) =
              1 / (((k : ℝ) * ((k + 1 : ℕ) : ℝ)) / 2) by field_simp]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
          push_cast
          nlinarith only [hk_one]
        calc (floorQuotientPrefix D c k - 1) ^ 2 * (1 / (k : ℝ) ^ 2)
            ≤ (floorQuotientPrefix D c k - 1) ^ 2 *
                (2 * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
          _ = _ := by ring
      refine (Finset.sum_le_sum hpt_k).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [hexcess_eq]
      have hbij :
          (∑ k ∈ Finset.Icc (V + 1) (2 * V),
              (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) *
                (floorQuotientPrefix D c k - 1) ^ 2)) =
            ∑ r ∈ Finset.range V,
              (((V + r + 1 : ℕ) : ℝ)⁻¹ - ((V + r + 2 : ℕ) : ℝ)⁻¹) *
                (floorQuotientPrefix D c (V + r + 1) - 1) ^ 2 := by
        refine Finset.sum_nbij' (fun k => k - (V + 1)) (fun r => V + r + 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro r hr; have := Finset.mem_range.mp hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
        · intro _ _; omega
        · intro k hk; have := (Finset.mem_Icc.mp hk).1
          rw [show V + (k - (V + 1)) + 1 = k by omega,
            show V + (k - (V + 1)) + 2 = k + 1 by omega]
      rw [hbij]
      exact hsum_tail.sum_le_tsum (Finset.range V) (fun r _ => hterm_nn r)
    have hsq_ineq : ((c₀ / 4) * Real.sqrt (V : ℝ)) ^ 2 ≤ ((9 / 2) * S_harm) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hSharm_ge 2
    rw [mul_pow, Real.sq_sqrt hV_pos.le, mul_pow] at hsq_ineq
    have hcomb : (c₀ / 4) ^ 2 * (V : ℝ) ≤
        (9 / 2) ^ 2 * ((V : ℝ) * (2 * (poleClearedFloorSeries D c - 1))) :=
      hsq_ineq.trans (mul_le_mul_of_nonneg_left
        (hCS.trans (mul_le_mul_of_nonneg_left hsum_sq_le_excess hV_pos.le)) (by norm_num))
    have hexcess_ge : c₀ ^ 2 / 648 ≤ poleClearedFloorSeries D c - 1 := by
      have h1 : (V : ℝ) * (c₀ ^ 2 / 16) ≤
          (V : ℝ) * ((81 / 2) * (poleClearedFloorSeries D c - 1)) := by
        linarith only [hcomb]
      have h2 := le_of_mul_le_mul_left h1 hV_pos
      linarith only [h2]
    have hc_le : min (2 / 3) (c₀ ^ 2 / 648) ≤ c₀ ^ 2 / 648 := min_le_right _ _
    linarith only [hexcess_ge, hc_le]

/-- **Universal strict `> 1` floor for constant-first-octave completions:**
there exists an unconditional constant `c_* > 0` such that for infinitely many `V : ℕ`, every
`D ≥ 2 V`, every `α ∈ ℝ`, and every pole-and-slope-cleared `c : ℕ → ℝ` satisfying `c(d) = μ(d)` on
`1 ≤ d ≤ V` and `c(d) = α` on `V < d ≤ 2 V` obeys `poleClearedFloorSeries D c ≥ 1 + c_*`. -/
theorem exists_frequently_constantFirstOctave_floorSeries_ge :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∃ᶠ V : ℕ in atTop,
        ∀ (D : ℕ) (α : ℝ) (c : ℕ → ℝ),
          2 * V ≤ D →
          (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0 →
          -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1 →
          (∀ d : ℕ, 1 ≤ d → d ≤ V → c d = (ArithmeticFunction.moebius d : ℝ)) →
          (∀ d : ℕ, V < d → d ≤ 2 * V → c d = α) →
          1 + c_star ≤ poleClearedFloorSeries D c := by
  obtain ⟨c₀, hc₀_pos, hfreq_u, -⟩ := mertensAffineBox_omega_pm_sqrt
  set c_star : ℝ := min (2 / 3) (c₀ ^ 2 / 648)
  have hc_star_pos : 0 < c_star := by dsimp only [c_star]; positivity
  refine ⟨c_star, hc_star_pos, ?_⟩
  rw [Filter.frequently_atTop]
  intro V₀
  -- Choose `u` arbitrarily large with `c₀ e^{u / 2} < mertensAffineBox u`.
  set U_min : ℝ := max ((max V₀ 100 : ℕ) : ℝ) ((96 / c₀) ^ 2 + 1)
  have hU_pos : 0 < U_min := by dsimp only [U_min]; positivity
  obtain ⟨u, hu_min, hu_box⟩ :=
    (Filter.frequently_atTop.mp hfreq_u) (Real.log U_min + 1)
  have hexp_gt : U_min < Real.exp u := by
    calc U_min = Real.exp (Real.log U_min) := (Real.exp_log hU_pos).symm
      _ < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
  set V : ℕ := ⌊Real.exp u⌋₊
  have hV_ge_max : max V₀ 100 ≤ V :=
    Nat.le_floor ((le_max_left _ _).trans hexp_gt.le)
  have hV_ge_V₀ : V₀ ≤ V := le_trans (le_max_left V₀ 100) hV_ge_max
  have hV100 : 100 ≤ V := le_trans (le_max_right V₀ 100) hV_ge_max
  have hV1 : 1 ≤ V := by omega
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  have hV_sqrt_ge : 96 / c₀ ≤ Real.sqrt (V : ℝ) := by
    have hV_gt : (96 / c₀) ^ 2 ≤ (V : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Real.exp u)
      have h1 : (96 / c₀) ^ 2 + 1 < Real.exp u := lt_of_le_of_lt (le_max_right _ _) hexp_gt
      change (96 / c₀) ^ 2 ≤ (⌊Real.exp u⌋₊ : ℝ)
      linarith
    calc 96 / c₀ = Real.sqrt ((96 / c₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (V : ℝ) := Real.sqrt_le_sqrt hV_gt
  -- Lower-bound `mertensAffineBox (log V)` from `mertensAffineBox u > c₀ e^{u / 2}`.
  have hbox_logV : (c₀ / 2) * Real.sqrt (V : ℝ) ≤
      ∫ v in Set.Ioc (1 / (V : ℝ)) affineBoxWidth,
        mertensAffineDiff ((V : ℝ) * Real.exp v) := by
    set u_V : ℝ := Real.log (V : ℝ)
    set Δ : ℝ := u - u_V
    have hV_le_exp : (V : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
    have hexp_lt_V1 : Real.exp u < (V : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
    have hΔ0 : 0 ≤ Δ := by
      dsimp only [Δ, u_V]
      have := Real.log_le_log hV_pos hV_le_exp
      rw [Real.log_exp] at this; linarith
    have hΔ_le_inv : Δ ≤ 1 / (V : ℝ) := by
      have hexp_Δ : Real.exp Δ = Real.exp u / (V : ℝ) := by
        dsimp only [Δ, u_V]; rw [Real.exp_sub, Real.exp_log hV_pos]
      have hle1 : Real.exp Δ ≤ 1 + 1 / (V : ℝ) := by
        rw [hexp_Δ, div_le_iff₀ hV_pos]
        have : (1 + 1 / (V : ℝ)) * (V : ℝ) = (V : ℝ) + 1 := by field_simp [hV_pos.ne']
        linarith
      have hlog := Real.log_le_log (Real.exp_pos Δ) hle1
      rw [Real.log_exp] at hlog
      exact hlog.trans ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring))
    have hinv_lt_δ : 1 / (V : ℝ) < affineBoxWidth := by
      have h1 : 1 / (V : ℝ) ≤ 1 / 100 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hV100)
      linarith [affineBoxWidth_ge_one_div_sixteen]
    have hΔ_le_δ : Δ ≤ affineBoxWidth := hΔ_le_inv.trans hinv_lt_δ.le
    -- Compare `mertensAffineBox u` and `mertensAffineBox u_V` by shifting `v ↦ v + Δ`.
    let f_V : ℝ → ℝ := fun w => mertensAffineDiff ((V : ℝ) * Real.exp w)
    have hfV_meas : Measurable f_V :=
      measurable_mertensAffineDiff.comp (measurable_const.mul Real.measurable_exp)
    have hfV_le : ∀ w ∈ Set.Icc (0 : ℝ) (affineBoxWidth + Δ), ‖f_V w‖ ≤ 12 * (V : ℝ) := by
      intro w hw
      rw [Real.norm_eq_abs]
      have hexp_w : Real.exp w ≤ 2 := by
        have hw_le : w ≤ Real.log (16 / 15) + 1 / 100 := by
          have : Δ ≤ 1 / 100 :=
            hΔ_le_inv.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hV100))
          unfold affineBoxWidth at hw; linarith [hw.2]
        have he100 : Real.exp (1 / 100 : ℝ) ≤ 100 / 99 := by
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 99 / 100 by norm_num)
          have h2 : (1 / 100 : ℝ) ≤ Real.log (100 / 99 : ℝ) := by
            have : Real.log (100 / 99 : ℝ) = -Real.log (99 / 100 : ℝ) := by
              rw [← Real.log_inv]; norm_num
            linarith
          exact (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (by norm_num))
        calc Real.exp w ≤ Real.exp (Real.log (16 / 15) + 1 / 100) := Real.exp_le_exp.mpr hw_le
          _ = (16 / 15) * Real.exp (1 / 100) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
          _ ≤ (16 / 15) * (100 / 99) := by nlinarith
          _ ≤ 2 := by norm_num
      calc |mertensAffineDiff ((V : ℝ) * Real.exp w)|
          ≤ 6 * ((V : ℝ) * Real.exp w) := abs_mertensAffineDiff_le (by positivity)
        _ ≤ 6 * ((V : ℝ) * 2) := by nlinarith
        _ = 12 * (V : ℝ) := by ring
    have hfV_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ affineBoxWidth + Δ →
        IntegrableOn f_V (Set.Ioc a b) := by
      intro a b ha0 hab hb_hi
      have hconst : IntegrableOn (fun _ : ℝ => 12 * (V : ℝ)) (Set.Ioc a b) := by
        rw [integrableOn_const_iff, Real.volume_Ioc]; exact Or.inr ENNReal.ofReal_lt_top
      refine hconst.mono' hfV_meas.aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with w hw
      exact hfV_le w ⟨le_trans ha0 hw.1.le, le_trans hw.2 hb_hi⟩
    have hbox_u_eq : mertensAffineBox u = ∫ w in Set.Ioc Δ (affineBoxWidth + Δ), f_V w := by
      unfold mertensAffineBox
      have hpt : ∀ v : ℝ, mertensAffineDiff (Real.exp (u + v)) = f_V (v + Δ) := fun v => by
        dsimp only [f_V, Δ, u_V]
        rw [show u + v = Real.log (V : ℝ) + (v + (u - Real.log (V : ℝ))) by ring,
          Real.exp_add, Real.exp_log hV_pos]
      simp_rw [hpt]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_add_right_eq_self
          (fun w => (Set.Ioc Δ (affineBoxWidth + Δ)).indicator f_V w) Δ]
      congr 1; ext v
      by_cases hv : v ∈ Set.Ioc (0 : ℝ) affineBoxWidth
      · rw [Set.indicator_of_mem hv,
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem]
        intro hmem
        exact hv ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hbox_uV_eq : mertensAffineBox u_V = ∫ w in Set.Ioc 0 affineBoxWidth, f_V w := by
      unfold mertensAffineBox
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
      dsimp only [f_V, u_V]; rw [Real.exp_add, Real.exp_log hV_pos]
    -- Split both `(0, δ]` and `(Δ, δ + Δ]` across `Δ` and `δ`.
    have hu_split : (∫ w in Set.Ioc Δ (affineBoxWidth + Δ), f_V w) =
        (∫ w in Set.Ioc Δ affineBoxWidth, f_V w) +
          (∫ w in Set.Ioc affineBoxWidth (affineBoxWidth + Δ), f_V w) := by
      rw [← MeasureTheory.setIntegral_union
        (by rw [Set.disjoint_left]; intro w h1 h2; exact not_lt.mpr h1.2 h2.1)
        measurableSet_Ioc (hfV_int hΔ0 hΔ_le_δ (by linarith))
        (hfV_int affineBoxWidth_pos.le (by linarith) le_rfl),
        Set.Ioc_union_Ioc_eq_Ioc hΔ_le_δ (by linarith)]
    have huV_split : (∫ w in Set.Ioc (0 : ℝ) affineBoxWidth, f_V w) =
        (∫ w in Set.Ioc 0 Δ, f_V w) + (∫ w in Set.Ioc Δ affineBoxWidth, f_V w) := by
      rw [← MeasureTheory.setIntegral_union
        (by rw [Set.disjoint_left]; intro w h1 h2; exact not_lt.mpr h1.2 h2.1)
        measurableSet_Ioc (hfV_int le_rfl hΔ0 (by linarith [affineBoxWidth_pos]))
        (hfV_int hΔ0 hΔ_le_δ (by linarith)),
        Set.Ioc_union_Ioc_eq_Ioc hΔ0 hΔ_le_δ]
    have hshort_bound : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ affineBoxWidth + Δ → b - a ≤ 1 / (V : ℝ) →
        |∫ w in Set.Ioc a b, f_V w| ≤ 12 := by
      intro a b ha0 hab hb_hi hlen
      have hn := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Set.Ioc a b) (C := 12 * (V : ℝ))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        fun w hw => hfV_le w ⟨le_trans ha0 hw.1.le, le_trans hw.2 hb_hi⟩
      rw [Real.norm_eq_abs, MeasureTheory.Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hn
      calc |∫ w in Set.Ioc a b, f_V w|
          ≤ (12 * (V : ℝ)) * (b - a) := hn
        _ ≤ (12 * (V : ℝ)) * (1 / (V : ℝ)) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 12 := by field_simp [hV_pos.ne']
    have hb1 := hshort_bound affineBoxWidth_pos.le (by linarith : affineBoxWidth ≤ affineBoxWidth + Δ)
      le_rfl (by linarith)
    have hb2 := hshort_bound le_rfl hΔ0 (by linarith [affineBoxWidth_pos]) (by linarith)
    have hb3 := hshort_bound le_rfl (by positivity : (0 : ℝ) ≤ 1 / (V : ℝ))
      (by linarith) (by rw [sub_zero])
    have huV_split_inv : (∫ w in Set.Ioc (0 : ℝ) affineBoxWidth, f_V w) =
        (∫ w in Set.Ioc 0 (1 / (V : ℝ)), f_V w) +
          (∫ w in Set.Ioc (1 / (V : ℝ)) affineBoxWidth, f_V w) := by
      rw [← MeasureTheory.setIntegral_union
        (by rw [Set.disjoint_left]; intro w h1 h2; exact not_lt.mpr h1.2 h2.1)
        measurableSet_Ioc (hfV_int le_rfl (by positivity) (by linarith))
        (hfV_int (by positivity) hinv_lt_δ.le (by linarith)),
        Set.Ioc_union_Ioc_eq_Ioc (by positivity) hinv_lt_δ.le]
    have hsqrt_le_exp : Real.sqrt (V : ℝ) ≤ Real.exp (u / 2) := by
      calc Real.sqrt (V : ℝ) ≤ Real.sqrt (Real.exp u) := Real.sqrt_le_sqrt hV_le_exp
        _ = Real.exp (u / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hc0_sqrt_ge96 : 96 ≤ c₀ * Real.sqrt (V : ℝ) := by
      have := mul_le_mul_of_nonneg_left hV_sqrt_ge hc₀_pos.le
      rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at this
    have hdiff_le24 : mertensAffineBox u - mertensAffineBox u_V ≤ 24 := by
      rw [hbox_u_eq, hbox_uV_eq, hu_split, huV_split]
      linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).1]
    have hhead_le12 : (∫ w in Set.Ioc (0 : ℝ) (1 / (V : ℝ)), f_V w) ≤ 12 := (abs_le.mp hb3).2
    have hmain_ge : c₀ * Real.sqrt (V : ℝ) - 36 ≤
        ∫ w in Set.Ioc (1 / (V : ℝ)) affineBoxWidth, f_V w := by
      have : c₀ * Real.sqrt (V : ℝ) ≤ mertensAffineBox u :=
        (mul_le_mul_of_nonneg_left hsqrt_le_exp hc₀_pos.le).trans hu_box.le
      rw [hbox_uV_eq, huV_split_inv] at hdiff_le24
      linarith
    linarith
  -- Witness `V ≥ V₀` now works uniformly for EVERY `D ≥ 2 V`, `α ∈ ℝ`, and `c`.
  exact ⟨V, hV_ge_V₀,
    constantFirstOctave_floorSeries_ge_of_affineBox_ge hc₀_pos hV100 hV_sqrt_ge hbox_logV⟩

/-- **Specialization to `jetClearedMoebius V`:**
there exists an unconditional constant `c_* > 0` such that
`poleClearedFloorSeries (32 * V) (jetClearedMoebius V) ≥ 1 + c_*` for infinitely many `V : ℕ`. -/
theorem exists_frequently_jetClearedMoebius_floorSeries_ge :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∃ᶠ V : ℕ in atTop,
        1 + c_star ≤ poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) := by
  obtain ⟨c_star, hc_pos, hfreq⟩ := exists_frequently_constantFirstOctave_floorSeries_ge
  refine ⟨c_star, hc_pos, ?_⟩
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun V ⟨hV_all, hV1⟩ => ?_
  obtain ⟨hpole, hslope⟩ := ReflectedVaughan.jetClearedMoebius_doubleJet_annihilation hV1
  refine hV_all (32 * V)
    (ReflectedVaughan.jetClearedCoeffLower V / ReflectedVaughan.lowerOctaveHarmonic V)
    (ReflectedVaughan.jetClearedMoebius V) (by omega) hpole hslope ?_ ?_
  · intro d hd1 hdV
    change (if d = 0 then 0 else if d ≤ V then (ArithmeticFunction.moebius d : ℝ) else _) = _
    rw [if_neg (by omega), if_pos hdV]
  · intro d hd_gt hd_le
    change (if d = 0 then 0 else if d ≤ V then _ else if d ≤ 4 * V then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- **Pole-cleared `μ`-modulated linear Möbius taper `ã_y` (`2 ≤ y`):**
agrees with `μ(d)(1 - log d / log y)` on `2 ≤ d ≤ y`, clears the `s = 1` pole at `d = 1`,
and vanishes outside `[1, y]`. -/
def poleClearedLinearMoebius (y d : ℕ) : ℝ :=
  if d = 1 then
    -(∑ n ∈ Finset.Icc 2 y,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (1 - Real.log (n : ℝ) / Real.log (y : ℝ)) / (n : ℝ))
  else if 2 ≤ d ∧ d ≤ y then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 - Real.log (d : ℝ) / Real.log (y : ℝ))
  else 0

/-- **Exact pole clearance and squarefree-Mertens jump cancellation for `poleClearedLinearMoebius`:**
for every `y ≥ 2`, `∑_{1 ≤ d ≤ y} ã_y(d) / d = 0`, and for every `1 ≤ k ≤ y`,
`S_k(ã_y) - 1 = (ψ(k) - k) / log y - k (m(y) + (B(y) - 1) / log y)`, reducing the entire `[1, y]`
floor-quotient excess purely to the Chebyshev prime error minus an `o(1 / log y)` linear drift. -/
theorem poleClearedLinearMoebius_pole_and_prefix_eq {y : ℕ} (hy : 2 ≤ y) :
    (∑ d ∈ Finset.Icc 1 y, poleClearedLinearMoebius y d / (d : ℝ)) = 0 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ y →
      floorQuotientPrefix y (poleClearedLinearMoebius y) k - 1 =
        (Chebyshev.psi (k : ℝ) - (k : ℝ)) / Real.log (y : ℝ) -
          (k : ℝ) *
            (GaloisForLFunctions.ArithmeticProduction.harmonicMoebius y +
              (_root_.RHTower.Sieve.moebiusLogHarmonicPartial y - 1) / Real.log (y : ℝ)) := by
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hsplit_1y : Finset.Icc 1 y = insert 1 (Finset.Icc 2 y) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 y := by simp
  have ha1 : poleClearedLinearMoebius y 1 =
      -(∑ n ∈ Finset.Icc 2 y,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            (1 - Real.log (n : ℝ) / Real.log (y : ℝ)) / (n : ℝ)) := if_pos rfl
  have ha_ge2 : ∀ d ∈ Finset.Icc 2 y,
      poleClearedLinearMoebius y d =
        GaloisForLFunctions.ArithmeticProduction.linearCoeff y d := by
    intro d hd
    obtain ⟨hd2, hdy⟩ := Finset.mem_Icc.mp hd
    unfold poleClearedLinearMoebius GaloisForLFunctions.ArithmeticProduction.linearCoeff
    rw [if_neg (by omega), if_pos ⟨hd2, hdy⟩]
  have hpole : (∑ d ∈ Finset.Icc 1 y, poleClearedLinearMoebius y d / (d : ℝ)) = 0 := by
    rw [hsplit_1y, Finset.sum_insert hnot1, Nat.cast_one, div_one, ha1]
    have hc : ∀ d ∈ Finset.Icc 2 y,
        poleClearedLinearMoebius y d / (d : ℝ) =
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            (1 - Real.log (d : ℝ) / Real.log (y : ℝ)) / (d : ℝ) := by
      intro d hd
      rw [ha_ge2 d hd]
      rfl
    rw [Finset.sum_congr rfl hc]
    ring
  refine ⟨hpole, fun k hk1 hky => ?_⟩
  -- Express `poleClearedLinearMoebius y 1 - 1` via `harmonicMoebius y` and `moebiusLogHarmonicPartial y`.
  have ha1_sub1 :
      poleClearedLinearMoebius y 1 - 1 =
        -(GaloisForLFunctions.ArithmeticProduction.harmonicMoebius y +
          _root_.RHTower.Sieve.moebiusLogHarmonicPartial y / Real.log (y : ℝ)) := by
    have hlin1 : GaloisForLFunctions.ArithmeticProduction.linearCoeff y 1 / (1 : ℝ) = 1 := by
      unfold GaloisForLFunctions.ArithmeticProduction.linearCoeff
      simp
    have hsum_lin :
        (∑ d ∈ Finset.Icc 1 y,
            GaloisForLFunctions.ArithmeticProduction.linearCoeff y d / (d : ℝ)) =
          1 + ∑ n ∈ Finset.Icc 2 y,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
              (1 - Real.log (n : ℝ) / Real.log (y : ℝ)) / (n : ℝ) := by
      rw [hsplit_1y, Finset.sum_insert hnot1, Nat.cast_one, hlin1]
      rfl
    have hB_eq : _root_.RHTower.Sieve.moebiusLogHarmonicPartial y =
        -(∑ d ∈ Finset.Icc 1 y,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ) / (d : ℝ)) := by
      unfold _root_.RHTower.Sieve.moebiusLogHarmonicPartial
      rw [Finset.sum_range_succ', _root_.RHTower.Sieve.moebiusLogHarmonicTerm_zero, add_zero,
        _root_.RHTower.sum_range_succ_eq_sum_Icc, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
      unfold _root_.RHTower.Sieve.moebiusLogHarmonicTerm
      rw [Real.rpow_neg_one]; field_simp [hd_pos.ne']
    have hm_eq : GaloisForLFunctions.ArithmeticProduction.harmonicMoebius y =
        ∑ d ∈ Finset.Icc 1 y, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) := rfl
    have hlin_decomp :
        (∑ d ∈ Finset.Icc 1 y,
            GaloisForLFunctions.ArithmeticProduction.linearCoeff y d / (d : ℝ)) =
          GaloisForLFunctions.ArithmeticProduction.harmonicMoebius y +
            _root_.RHTower.Sieve.moebiusLogHarmonicPartial y / Real.log (y : ℝ) := by
      rw [hm_eq, hB_eq, neg_div, ← sub_eq_add_neg, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold GaloisForLFunctions.ArithmeticProduction.linearCoeff
      ring
    linarith
  -- Compare `floorQuotientPrefix y (poleClearedLinearMoebius y) k` with `linearCoeff y`.
  have hprefix_diff :
      floorQuotientPrefix y (poleClearedLinearMoebius y) k =
        (poleClearedLinearMoebius y 1 - 1) * (k : ℝ) +
          ∑ d ∈ Finset.Icc 1 y,
            GaloisForLFunctions.ArithmeticProduction.linearCoeff y d * ((k / d : ℕ) : ℝ) := by
    unfold floorQuotientPrefix
    rw [hsplit_1y, Finset.sum_insert hnot1, Finset.sum_insert hnot1, Nat.div_one]
    have hlin1 : GaloisForLFunctions.ArithmeticProduction.linearCoeff y 1 = 1 := by
      unfold GaloisForLFunctions.ArithmeticProduction.linearCoeff; simp
    have htail_eq :
        (∑ d ∈ Finset.Icc 2 y, poleClearedLinearMoebius y d * ((k / d : ℕ) : ℝ)) =
          ∑ d ∈ Finset.Icc 2 y,
            GaloisForLFunctions.ArithmeticProduction.linearCoeff y d * ((k / d : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun d hd => by rw [ha_ge2 d hd]
    rw [hlin1, htail_eq]; ring
  have hlin_eval :
      (∑ d ∈ Finset.Icc 1 y,
          GaloisForLFunctions.ArithmeticProduction.linearCoeff y d * ((k / d : ℕ) : ℝ)) =
        1 + Chebyshev.psi (k : ℝ) / Real.log (y : ℝ) := by
    rw [GaloisForLFunctions.ArithmeticProduction.sum_mul_nat_div _ hky]
    simp_rw [GaloisForLFunctions.ArithmeticProduction.sum_divisors_linearCoeff]
    rw [Finset.sum_add_distrib,
      GaloisForLFunctions.ArithmeticProduction.sum_Icc_ite_eq_one hk1, ← Finset.sum_div]
    have hpsi := GaloisForLFunctions.ArithmeticProduction.sum_Icc_vonMangoldt_eq_psi (k : ℝ)
    rw [Nat.floor_natCast] at hpsi
    rw [hpsi]
  rw [hprefix_diff, hlin_eval, ha1_sub1]
  field_simp [hlogy.ne']
  ring

/-- **Unconditional unit asymptotic log-slope of `poleClearedLinearMoebius`:**
`-∑_{1 ≤ d ≤ y} ã_y(d) (log d) / d → 1` as `y → ∞`. -/
theorem tendsto_poleClearedLinearMoebius_logSlope_one :
    Tendsto
      (fun y : ℕ =>
        -(∑ d ∈ Finset.Icc 1 y,
            poleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)))
      atTop (𝓝 1) := by
  -- Express the log-slope for `y ≥ 2` by summation by parts against `moebiusLogHarmonicPartial`.
  have hsbp : ∀ y : ℕ, 2 ≤ y →
      -(∑ d ∈ Finset.Icc 1 y,
          poleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)) - 1 =
        (1 / Real.log (y : ℝ)) *
          ∑ i ∈ Finset.Icc 1 (y - 1),
            (_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1) *
              (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
    intro y hy
    have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    let b : ℕ → ℝ := fun n =>
      if n = 0 then 1 else 1 - Real.log (n : ℝ) / Real.log (y : ℝ)
    have hsum_eq_range :
        -(∑ d ∈ Finset.Icc 1 y,
            poleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)) =
          ∑ n ∈ Finset.range (y + 1),
            _root_.RHTower.Sieve.moebiusLogHarmonicTerm n * b n := by
      rw [Finset.sum_range_succ', _root_.RHTower.Sieve.moebiusLogHarmonicTerm_zero, zero_mul,
        add_zero,
        _root_.RHTower.sum_range_succ_eq_sum_Icc
          (fun d => _root_.RHTower.Sieve.moebiusLogHarmonicTerm d * b d) y,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd1, hdy⟩ := Finset.mem_Icc.mp hd
      rcases eq_or_lt_of_le hd1 with rfl | hd2
      · simp [_root_.RHTower.Sieve.moebiusLogHarmonicTerm]
      · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        dsimp only [b, poleClearedLinearMoebius]
        rw [if_neg (by omega : d ≠ 1), if_pos ⟨hd2, hdy⟩, if_neg (by omega : d ≠ 0)]
        unfold _root_.RHTower.Sieve.moebiusLogHarmonicTerm
        rw [Real.rpow_neg_one]; field_simp [hd_pos.ne']
    have habel := _root_.RHTower.deningerAbelSummation
      _root_.RHTower.Sieve.moebiusLogHarmonicTerm b y
    change (∑ n ∈ Finset.range (y + 1),
        _root_.RHTower.Sieve.moebiusLogHarmonicTerm n * b n) =
      _root_.RHTower.Sieve.moebiusLogHarmonicPartial y * b y +
        ∑ i ∈ Finset.range y,
          _root_.RHTower.Sieve.moebiusLogHarmonicPartial i * (b i - b (i + 1)) at habel
    have hby0 : b y = 0 := by
      dsimp only [b]; rw [if_neg (by omega), div_self hlogy.ne', sub_self]
    have hA0 : _root_.RHTower.Sieve.moebiusLogHarmonicPartial 0 = 0 := by
      simp [_root_.RHTower.Sieve.moebiusLogHarmonicPartial]
    rw [hsum_eq_range, habel, hby0, mul_zero, zero_add]
    have hrange_eq :
        (∑ i ∈ Finset.range y,
            _root_.RHTower.Sieve.moebiusLogHarmonicPartial i * (b i - b (i + 1))) =
          (1 / Real.log (y : ℝ)) *
            ∑ i ∈ Finset.Icc 1 (y - 1),
              _root_.RHTower.Sieve.moebiusLogHarmonicPartial i *
                (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
      rw [show y = (y - 1) + 1 by omega, Finset.sum_range_succ', hA0, zero_mul, add_zero,
        _root_.RHTower.sum_range_succ_eq_sum_Icc
          (fun i => _root_.RHTower.Sieve.moebiusLogHarmonicPartial i * (b i - b (i + 1))) (y - 1),
        show y - 1 + 1 = y by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      dsimp only [b]
      rw [if_neg (by omega : i ≠ 0), if_neg (by omega : i + 1 ≠ 0)]
      field_simp [hlogy.ne']; ring
    have hlog_tel : ∀ K : ℕ, 1 ≤ K →
        (∑ i ∈ Finset.Icc 1 K, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) =
          Real.log ((K + 1 : ℕ) : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
    have hone_eq : (1 : ℝ) = (1 / Real.log (y : ℝ)) *
        ∑ i ∈ Finset.Icc 1 (y - 1), (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
      rw [hlog_tel (y - 1) (by omega), show y - 1 + 1 = y by omega,
        one_div_mul_cancel hlogy.ne']
    rw [hrange_eq]
    calc (1 / Real.log (y : ℝ)) *
            (∑ i ∈ Finset.Icc 1 (y - 1),
              _root_.RHTower.Sieve.moebiusLogHarmonicPartial i *
                (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) - 1
        = (1 / Real.log (y : ℝ)) *
            (∑ i ∈ Finset.Icc 1 (y - 1),
              _root_.RHTower.Sieve.moebiusLogHarmonicPartial i *
                (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) -
          (1 / Real.log (y : ℝ)) *
            (∑ i ∈ Finset.Icc 1 (y - 1),
              (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) := by
          rw [← hone_eq]
      _ = (1 / Real.log (y : ℝ)) *
            ∑ i ∈ Finset.Icc 1 (y - 1),
              (_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1) *
                (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
  -- Cesàro logarithmic limit from `tendsto_moebiusLogHarmonicPartial_one`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    _root_.RHTower.Sieve.tendsto_moebiusLogHarmonicPartial_one (ε / 2) (half_pos hε)
  set N₁ : ℕ := max N₀ 1
  set C_head : ℝ := ∑ i ∈ Finset.Icc 1 N₁,
    |_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1| *
      (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))
  have hC_nn : 0 ≤ C_head := Finset.sum_nonneg fun i hi =>
    mul_nonneg (abs_nonneg _)
      (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1)
        (by exact_mod_cast (Nat.le_succ i))))
  have hhead_zero : Tendsto (fun y : ℕ => C_head / Real.log (y : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp hhead_zero) (ε / 2) (half_pos hε)
  refine ⟨max Y₀ (N₁ + 2), fun y hy => ?_⟩
  have hy_Y0 : Y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hy_N1 : N₁ + 2 ≤ y := le_trans (le_max_right _ _) hy
  have hy2 : 2 ≤ y := by omega
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  rw [Real.dist_eq, hsbp y hy2, abs_mul, abs_of_pos (one_div_pos.mpr hlogy)]
  have hsplit_N1 : Finset.Icc 1 (y - 1) = Finset.Icc 1 N₁ ∪ Finset.Icc (N₁ + 1) (y - 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_N1 : Disjoint (Finset.Icc 1 N₁) (Finset.Icc (N₁ + 1) (y - 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hsum_abs :
      |∑ i ∈ Finset.Icc 1 (y - 1),
          (_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1) *
            (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))| ≤
        C_head + (ε / 2) * Real.log (y : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt_abs : ∀ i ∈ Finset.Icc 1 (y - 1),
        |(_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1) *
            (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))| =
          |_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1| *
            (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hi1)
        (by exact_mod_cast (Nat.le_succ i))))]
    rw [Finset.sum_congr rfl hpt_abs, hsplit_N1, Finset.sum_union hdisj_N1]
    refine add_le_add le_rfl ?_
    have htail_le :
        (∑ i ∈ Finset.Icc (N₁ + 1) (y - 1),
            |_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1| *
              (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) ≤
          (ε / 2) * ∑ i ∈ Finset.Icc (N₁ + 1) (y - 1),
            (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_N0 : N₀ ≤ i := le_trans (le_max_left N₀ 1)
        (le_trans (by omega : N₁ ≤ N₁ + 1) (Finset.mem_Icc.mp hi).1)
      have hdist := hN₀ i hi_N0
      rw [Real.dist_eq] at hdist
      have hi1 : 1 ≤ i := le_trans (by omega : 1 ≤ N₁ + 1) (Finset.mem_Icc.mp hi).1
      exact mul_le_mul_of_nonneg_right hdist.le
        (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hi1)
          (by exact_mod_cast (Nat.le_succ i))))
    have htel_tail : ∀ K : ℕ, N₁ ≤ K →
        (∑ i ∈ Finset.Icc (N₁ + 1) K, (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))) =
          Real.log ((K + 1 : ℕ) : ℝ) - Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have hemp : Finset.Icc (N₁ + 1) N₁ = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, sub_self]
      | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
    refine htail_le.trans ?_
    rw [htel_tail (y - 1) (by omega), show y - 1 + 1 = y by omega]
    have hlogN1_nn : 0 ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₁ + 1))
    nlinarith
  have hhead_lt : C_head / Real.log (y : ℝ) < ε / 2 := by
    have h1 := hY₀ y hy_Y0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nn hlogy.le)] at h1
    exact h1
  calc (1 / Real.log (y : ℝ)) *
        |∑ i ∈ Finset.Icc 1 (y - 1),
          (_root_.RHTower.Sieve.moebiusLogHarmonicPartial i - 1) *
            (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))|
      ≤ (1 / Real.log (y : ℝ)) * (C_head + (ε / 2) * Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = C_head / Real.log (y : ℝ) + ε / 2 := by field_simp [hlogy.ne']
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_lt le_rfl
    _ = ε := add_halves ε

#print axioms tsum_floorQuotientPrefix_eq_neg_logSum
#print axioms poleClearedFloorSeries_sub_one_eq_tsum_sq
#print axioms poleClearedFloorSeries_sub_one_eq_tail_sq_of_moebius_prefix
#print axioms integral_mertensAffineBox_mul_cexp
#print axioms mertensAffineBox_omega_pm_sqrt
#print axioms floorQuotientPrefix_sub_one_eq_of_constantFirstOctave
#print axioms exists_frequently_constantFirstOctave_floorSeries_ge
#print axioms exists_frequently_jetClearedMoebius_floorSeries_ge
#print axioms poleClearedLinearMoebius_pole_and_prefix_eq
#print axioms tendsto_poleClearedLinearMoebius_logSlope_one

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end
