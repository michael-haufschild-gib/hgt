import GaloisForLFunctions.goldbach.CircleMethod.BandMatchedMinimalHalfGridAndEdgeSpike

/-!
# Archimedean Major-Arc Step-Lipschitz Rigidity, Discrete First-Difference Plancherel Identity, and Coherent Mod-`6` Resonance Spikes

Widening the zero-mode major arc `{0}` on `range R'` to a symmetric low-frequency Archimedean
(`q = 1`) major-arc window `isArchimedeanArc R' H r := r ≤ H ∨ R' ≤ r + H` resolves smooth envelope
variation, but faces two exact arithmetic obstructions:

1. **Archimedean step-Lipschitz ceiling & adjacent-target minor-arc jump lower bound
   (`norm_archimedeanMajorArcFourier_step_le`, `archimedeanMinorArc_adjacent_jump_ge`):**
   Every `r ∈ isArchimedeanArc R' H` satisfies `‖ex (-(r / R')) - 1‖ ≤ 2π H / R'`, forcing
   `‖𝒜_{P_H}(K + 1) - 𝒜_{P_H}(K)‖ ≤ (2π H / R') ∑_{N < p ≤ 2 N} (log p)²`. Consequently, any
   singular-series jump `|G_N(2 (K + 1)) - G_N(2 K)|` between adjacent even targets (such as
   `2 K ≡ 0 (mod 6)` vs `2 (K + 1) ≡ 2 (mod 6)`) must be carried by
   `‖ℳ_{¬ P_H}(K + 1)‖ + ‖ℳ_{¬ P_H}(K)‖` whenever `H = o(N / log N)`.

2. **Exact discrete first-difference Plancherel identity (`sum_norm_sq_minorArc_firstDiff_eq`):**
   `∑_{K < R'} ‖ℳ_Q(K + 1) - ℳ_Q(K)‖² = (1 / R') ∑_{r < R', Q r} ‖ex (-(r / R')) - 1‖² ‖S_{2 R', N}(r)‖⁴`.

3. **Exact sign-coherent mod-`6` prime-sum spikes & minor-arc fourth-moment lower bound
   (`re_dyadicPrimeGridSum_mod_six_third`, `re_dyadicPrimeGridSum_mod_six_two_thirds`,
   `archimedeanMinorArc_fourth_moment_ge_mod_six_spikes`):**
   For `N ≥ 3` and `R' = 3 M` (`M ≥ 1`), every prime `p ∈ (N, 2 N]` satisfies `p mod 6 ∈ {1, 5}`,
   where `cos(2π p / 6) = +1 / 2` and `cos(2π p / 3) = -1 / 2` have **identical sign across all
   primes `p > 3`**, giving `Re S_{6 M, N}(M) = +(1 / 2) ∑ log p` and
   `Re S_{6 M, N}(2 M) = -(1 / 2) ∑ log p`. For every `H < M`, both `M` and `2 M` lie in the minor
   arcs `¬ isArchimedeanArc (3 * M) H`, forcing
   `(1 / (8 * (3 M))) (∑_{N < p ≤ 2 N} log p)⁴ ≤ ∑_{K < 3 M} ‖ℳ_{¬ P_H}(K)‖²`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Symmetric Archimedean (`q = 1`) Window and Step-Lipschitz Rigidity -/

/-- Symmetric low-frequency Archimedean (`q = 1`) major-arc window `min(r, R' - r) ≤ H` on
`range R'`. -/
def isArchimedeanArc (R' H r : ℕ) : Prop :=
  r ≤ H ∨ R' ≤ r + H

/-- Half-grid Fourier slice `(1 / R') ∑_{r < R', Q r} S_{2 R', N}(r)² ex(-K r / R')`. -/
def halfGridFourierSlice (R' N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (K : ℕ) : ℂ :=
  (1 / (R' : ℂ)) *
    ∑ r ∈ (range R').filter Q,
      dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))

/-- Archimedean (`q = 1`) major-arc Fourier approximation on `range R'`. -/
def archimedeanMajorArcFourier (R' N H K : ℕ) : ℂ :=
  halfGridFourierSlice R' N (isArchimedeanArc R' H) K

/-- Complementary minor-arc Fourier error outside `isArchimedeanArc R' H` on `range R'`. -/
def archimedeanMinorArcFourier (R' N H K : ℕ) : ℂ :=
  halfGridFourierSlice R' N (fun r => ¬ isArchimedeanArc R' H r) K

private lemma norm_ex_sub_one_le (θ : ℝ) :
    ‖ex θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have hsq : ‖ex θ - 1‖ ^ 2 ≤ (2 * Real.pi * |θ|) ^ 2 := by
    have hnorm_sq : ‖ex θ - 1‖ ^ 2 = 2 * (1 - Real.cos (2 * Real.pi * θ)) := by
      have h1 : (((‖ex θ - 1‖ ^ 2 : ℝ)) : ℂ) = (ex θ - 1) * (starRingEnd ℂ) (ex θ - 1) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re, map_sub, map_one, sub_mul, one_mul, mul_sub, mul_one,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ex] at hre
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, conj_ex, ex_re,
        mul_neg, Real.cos_neg] at hre
      linarith only [hre]
    have htrig : 1 - Real.cos (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) ^ 2 := by
      have hc2 : Real.cos (2 * Real.pi * θ) = Real.cos (2 * (Real.pi * θ)) := by ring_nf
      rw [hc2, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
      linarith only [hsc]
    have hsin_le : Real.sin (Real.pi * θ) ^ 2 ≤ (Real.pi * |θ|) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      have habs : |Real.sin (Real.pi * θ)| ≤ Real.pi * |θ| := by
        calc
          |Real.sin (Real.pi * θ)| ≤ |Real.pi * θ| := Real.abs_sin_le_abs
          _ = Real.pi * |θ| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [hnorm_sq, htrig]
    nlinarith only [hsin_le]
  have hrhs_nn : 0 ≤ 2 * Real.pi * |θ| := by positivity
  nlinarith only [hsq, norm_nonneg (ex θ - 1), hrhs_nn,
    mul_nonneg (norm_nonneg (ex θ - 1)) hrhs_nn]

private lemma norm_ex_neg_div_sub_one_le_of_archimedean {R' H r : ℕ}
    (hR'0 : 0 < R') (hr_lt : r < R') (harc : isArchimedeanArc R' H r) :
    ‖ex (-((r : ℝ) / (R' : ℝ))) - 1‖ ≤ 2 * Real.pi * (H : ℝ) / (R' : ℝ) := by
  have hR'r_pos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'0
  rcases harc with hlo | hhi
  · have h1 := norm_ex_sub_one_le (-((r : ℝ) / (R' : ℝ)))
    rw [abs_neg, abs_div, abs_of_nonneg (Nat.cast_nonneg r), abs_of_pos hR'r_pos] at h1
    have h2 : (r : ℝ) / (R' : ℝ) ≤ (H : ℝ) / (R' : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) hR'r_pos.le
    calc
      ‖ex (-((r : ℝ) / (R' : ℝ))) - 1‖ ≤ 2 * Real.pi * ((r : ℝ) / (R' : ℝ)) := h1
      _ ≤ 2 * Real.pi * ((H : ℝ) / (R' : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Real.pi * (H : ℝ) / (R' : ℝ) := by ring
  · have hshift : ex (-((r : ℝ) / (R' : ℝ))) = ex ((((R' - r : ℕ) : ℝ) / (R' : ℝ))) := by
      have harg : (((R' - r : ℕ) : ℝ) / (R' : ℝ)) = -((r : ℝ) / (R' : ℝ)) + ((1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub hr_lt.le]
        push_cast
        field_simp [hR'r_pos.ne']
        ring
      rw [harg, ex_add_int]
    rw [hshift]
    have h1 := norm_ex_sub_one_le (((R' - r : ℕ) : ℝ) / (R' : ℝ))
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hR'r_pos] at h1
    have hsub_le : R' - r ≤ H := by omega
    have h2 : ((R' - r : ℕ) : ℝ) / (R' : ℝ) ≤ (H : ℝ) / (R' : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsub_le) hR'r_pos.le
    calc
      ‖ex ((((R' - r : ℕ) : ℝ) / (R' : ℝ))) - 1‖
        ≤ 2 * Real.pi * (((R' - r : ℕ) : ℝ) / (R' : ℝ)) := h1
      _ ≤ 2 * Real.pi * ((H : ℝ) / (R' : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Real.pi * (H : ℝ) / (R' : ℝ) := by ring

/-- **Step-Lipschitz ceiling on Archimedean (`q = 1`) major-arc approximations:**
for every `N ≥ 2`, every `R' > 0` with `N ≤ 2 R'`, and every `H, K ∈ ℕ`,
`‖archimedeanMajorArcFourier R' N H (K + 1) - archimedeanMajorArcFourier R' N H K‖ ≤ (2π H / R') ∑_{N < p ≤ 2 N} (log p)²`. -/
theorem norm_archimedeanMajorArcFourier_step_le {R' N : ℕ}
    (hN : 2 ≤ N) (hR'0 : 0 < R') (hNR' : N ≤ 2 * R') (H K : ℕ) :
    ‖archimedeanMajorArcFourier R' N H (K + 1) - archimedeanMajorArcFourier R' N H K‖ ≤
      (2 * Real.pi * (H : ℝ) / (R' : ℝ)) *
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
  have hR'r_pos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'0
  unfold archimedeanMajorArcFourier halfGridFourierSlice
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hterm : ∀ r ∈ (range R').filter (isArchimedeanArc R' H),
      ‖dyadicPrimeGridSum (2 * R') N r ^ 2 *
          ex (-(((K + 1 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ))) -
        dyadicPrimeGridSum (2 * R') N r ^ 2 *
          ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ≤
        (2 * Real.pi * (H : ℝ) / (R' : ℝ)) * ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
    intro r hr
    obtain ⟨hr_mem, harc⟩ := mem_filter.mp hr
    have hsplit :
        ex (-(((K + 1 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ))) -
            ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) =
          ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) * (ex (-((r : ℝ) / (R' : ℝ))) - 1) := by
      have harg : -(((K + 1 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ)) =
          -((K : ℝ) * (r : ℝ) / (R' : ℝ)) + -((r : ℝ) / (R' : ℝ)) := by
        push_cast; ring
      rw [harg, ex_add]
      ring
    rw [← mul_sub, hsplit, norm_mul, norm_mul, norm_pow, norm_ex, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_ex_neg_div_sub_one_le_of_archimedean hR'0 (mem_range.mp hr_mem) harc) (sq_nonneg _)
  have hsum_sub :
      ∑ r ∈ (range R').filter (isArchimedeanArc R' H),
          ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 ≤
        ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hpars := sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid hN hR'0 hNR'
  calc
    (1 / (R' : ℝ)) *
        ‖∑ x ∈ (range R').filter (isArchimedeanArc R' H),
          (dyadicPrimeGridSum (2 * R') N x ^ 2 *
              ex (-(((K + 1 : ℕ) : ℝ) * (x : ℝ) / (R' : ℝ))) -
            dyadicPrimeGridSum (2 * R') N x ^ 2 *
              ex (-((K : ℝ) * (x : ℝ) / (R' : ℝ))))‖
      ≤ (1 / (R' : ℝ)) *
          ∑ r ∈ (range R').filter (isArchimedeanArc R' H),
            (2 * Real.pi * (H : ℝ) / (R' : ℝ)) * ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
          (by positivity)
    _ ≤ (1 / (R' : ℝ)) *
          ((2 * Real.pi * (H : ℝ) / (R' : ℝ)) *
            ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_sub (by positivity)) (by positivity)
    _ = (2 * Real.pi * (H : ℝ) / (R' : ℝ)) *
          ((1 / (R' : ℝ)) * ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2) := by ring
    _ = (2 * Real.pi * (H : ℝ) / (R' : ℝ)) *
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by rw [hpars]

/-- **Adjacent-target minor-arc jump lower bound:**
any jump `|G_N(2 (K + 1)) - G_N(2 K)|` between adjacent in-band even Goldbach targets exceeding
`(2π H / R') ∑_{N < p ≤ 2 N} (log p)²` must appear directly in
`‖archimedeanMinorArcFourier R' N H (K + 1)‖ + ‖archimedeanMinorArcFourier R' N H K‖`. -/
theorem archimedeanMinorArc_adjacent_jump_ge {R' N H K : ℕ}
    (hN : 2 ≤ N) (hR'0 : 0 < R') (hNR'1 : N - 1 ≤ R') (hNR'2 : N ≤ 2 * R')
    (hK : K ∈ Icc (N + 1) (2 * N - 2)) :
    |dyadicGoldbachWeight N (2 * (K + 1)) - dyadicGoldbachWeight N (2 * K)| -
        (2 * Real.pi * (H : ℝ) / (R' : ℝ)) *
          (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) ≤
      ‖archimedeanMinorArcFourier R' N H (K + 1)‖ +
        ‖archimedeanMinorArcFourier R' N H K‖ := by
  obtain ⟨hK_lo, hK_hi⟩ := mem_Icc.mp hK
  have hsplit : ∀ J ∈ Icc (N + 1) (2 * N - 1),
      (dyadicGoldbachWeight N (2 * J) : ℂ) =
        archimedeanMajorArcFourier R' N H J + archimedeanMinorArcFourier R' N H J := by
    intro J hJ
    rw [dyadicGoldbach_eq_minimal_halfGrid_fourier hN hR'0 hNR'1 hJ]
    unfold archimedeanMajorArcFourier archimedeanMinorArcFourier halfGridFourierSlice
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  have h1 := hsplit K (mem_Icc.mpr ⟨hK_lo, by omega⟩)
  have h2 := hsplit (K + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hdiff :
      (((dyadicGoldbachWeight N (2 * (K + 1)) - dyadicGoldbachWeight N (2 * K) : ℝ)) : ℂ) =
        (archimedeanMajorArcFourier R' N H (K + 1) - archimedeanMajorArcFourier R' N H K) +
          (archimedeanMinorArcFourier R' N H (K + 1) - archimedeanMinorArcFourier R' N H K) := by
    push_cast
    rw [h2, h1]
    ring
  have hnorm_eq :
      |dyadicGoldbachWeight N (2 * (K + 1)) - dyadicGoldbachWeight N (2 * K)| =
        ‖(((dyadicGoldbachWeight N (2 * (K + 1)) - dyadicGoldbachWeight N (2 * K) : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have htri1 := norm_add_le
    (archimedeanMajorArcFourier R' N H (K + 1) - archimedeanMajorArcFourier R' N H K)
    (archimedeanMinorArcFourier R' N H (K + 1) - archimedeanMinorArcFourier R' N H K)
  have htri2 := norm_sub_le
    (archimedeanMinorArcFourier R' N H (K + 1))
    (archimedeanMinorArcFourier R' N H K)
  have hstep := norm_archimedeanMajorArcFourier_step_le hN hR'0 hNR'2 H K
  rw [hnorm_eq, hdiff]
  linarith only [htri1, htri2, hstep]

/-! ## §2. Exact Discrete First-Difference Plancherel Identity -/

/-- **Exact discrete first-difference Plancherel identity on `range R'`:**
`∑_{K < R'} ‖halfGridFourierSlice R' N Q (K + 1) - halfGridFourierSlice R' N Q K‖² = (1 / R') ∑_{r < R', Q r} ‖ex(-(r / R')) - 1‖² ‖dyadicPrimeGridSum (2 R') N r‖⁴`. -/
theorem sum_norm_sq_minorArc_firstDiff_eq {R' : ℕ} (hR'0 : 0 < R') (N : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ K ∈ range R',
        ‖halfGridFourierSlice R' N Q (K + 1) - halfGridFourierSlice R' N Q K‖ ^ 2 =
      (1 / (R' : ℝ)) *
        ∑ r ∈ (range R').filter Q,
          ‖ex (-((r : ℝ) / (R' : ℝ))) - 1‖ ^ 2 * ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
  have hR'r_pos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'0
  let d : ℕ → ℂ := fun r =>
    if Q r then (ex (-((r : ℝ) / (R' : ℝ))) - 1) * dyadicPrimeGridSum (2 * R') N r ^ 2 else 0
  let c : ℕ → ℂ := fun r => (starRingEnd ℂ) (d r) / (R' : ℂ)
  have hdiff_eq : ∀ K : ℕ,
      halfGridFourierSlice R' N Q (K + 1) - halfGridFourierSlice R' N Q K =
        (1 / (R' : ℂ)) * ∑ r ∈ range R', d r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    intro K
    unfold halfGridFourierSlice
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [d]
    by_cases hq : Q r
    · rw [if_pos hq, if_pos hq]
      have harg : -(((K + 1 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ)) =
          -((K : ℝ) * (r : ℝ) / (R' : ℝ)) + -((r : ℝ) / (R' : ℝ)) := by
        push_cast; ring
      rw [harg, ex_add]
      ring
    · simp [hq]
  have hterm : ∀ K : ℕ,
      ‖halfGridFourierSlice R' N Q (K + 1) - halfGridFourierSlice R' N Q K‖ ^ 2 =
        Complex.normSq (∑ r ∈ range R', c r * ex ((r : ℝ) * (K : ℝ) / (R' : ℝ))) := by
    intro K
    rw [hdiff_eq K, ← RCLike.norm_conj, Complex.normSq_eq_norm_sq]
    congr 2
    rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, conj_ex]
    dsimp only [c]
    have hex_eq : ex (- -((K : ℝ) * (r : ℝ) / (R' : ℝ))) = ex ((r : ℝ) * (K : ℝ) / (R' : ℝ)) := by
      congr 1; ring
    rw [hex_eq]
    ring
  rw [Finset.sum_congr rfl fun K _ => hterm K, sum_normSq_eq hR'0 le_rfl c]
  have hc_norm : ∀ r ∈ range R',
      Complex.normSq (c r) =
        (if Q r then
          ‖ex (-((r : ℝ) / (R' : ℝ))) - 1‖ ^ 2 * ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4
        else 0) / ((R' : ℝ) ^ 2) := by
    intro r _
    dsimp only [c, d]
    rw [Complex.normSq_eq_norm_sq, norm_div, RingHomIsometric.norm_map, Complex.norm_natCast,
      div_pow]
    congr 1
    by_cases hq : Q r
    · rw [if_pos hq, if_pos hq, norm_mul, mul_pow, norm_pow]
      ring
    · simp [hq]
  rw [Finset.sum_congr rfl hc_norm, ← Finset.sum_div, ← Finset.sum_filter]
  field_simp [hR'r_pos.ne']

/-! ## §3. Coherent Mod-`6` Prime-Sum Evaluations and Minor-Arc Fourth-Moment Spike -/

private lemma prime_mod_six_eq_one_or_five {p : ℕ} (hpr : p.Prime) (hp3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hnot2 : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime hpr).mp h with h1 | hEq <;> omega
  have hnot3 : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hpr).mp h with h1 | hEq <;> omega
  have h2 : p % 2 ≠ 0 := fun h => hnot2 ⟨p / 2, by omega⟩
  have h3 : p % 3 ≠ 0 := fun h => hnot3 ⟨p / 3, by omega⟩
  omega

/-- **Exact sign-coherent mod-`6` evaluation at `r = M` (`R' = 3 M`, `N ≥ 3`):**
every prime `p ∈ (N, 2 N]` satisfies `p > 3`, so `p mod 6 ∈ {1, 5}` and `cos(2π p / 6) = +1 / 2`
for every term without cancellation. -/
theorem re_dyadicPrimeGridSum_mod_six_third {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) :
    (dyadicPrimeGridSum (6 * M) N M).re =
      (1 / 2 : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  unfold dyadicPrimeGridSum
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
  have hp3 : 3 < p := lt_of_le_of_lt hN (mem_Ioc.mp hmem).1
  have hre_mul :
      ((Real.log p : ℂ) * ex ((p : ℝ) * (M : ℝ) / ((6 * M : ℕ) : ℝ))).re =
        Real.log p * (ex ((p : ℝ) / 6)).re := by
    have hdiv : (p : ℝ) * (M : ℝ) / ((6 * M : ℕ) : ℝ) = (p : ℝ) / 6 := by
      push_cast; field_simp [hMr]
    rw [hdiv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_mul]
  let q : ℕ := p / 6
  have hex_half : (ex ((p : ℝ) / 6)).re = 1 / 2 := by
    rcases prime_mod_six_eq_one_or_five hpr hp3 with h1 | h5
    · have hp_eq : p = 6 * q + 1 := by dsimp only [q]; omega
      have harg : (p : ℝ) / 6 = (1 / 6 : ℝ) + ((q : ℤ) : ℝ) := by
        have hc : (p : ℝ) = 6 * (q : ℝ) + 1 := by exact_mod_cast hp_eq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_re,
        show 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    · have hp_eq : p = 6 * q + 5 := by dsimp only [q]; omega
      have harg : (p : ℝ) / 6 = (-1 / 6 : ℝ) + (((q + 1 : ℕ) : ℤ) : ℝ) := by
        have hc : (p : ℝ) = 6 * (q : ℝ) + 5 := by exact_mod_cast hp_eq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_re,
        show 2 * Real.pi * (-1 / 6 : ℝ) = -(Real.pi / 3) by ring,
        Real.cos_neg, Real.cos_pi_div_three]
  rw [hex_half]
  ring

/-- **Exact sign-coherent mod-`6` evaluation at `r = 2 M` (`R' = 3 M`, `N ≥ 3`):**
every prime `p ∈ (N, 2 N]` satisfies `cos(2π p / 3) = -1 / 2` without cancellation. -/
theorem re_dyadicPrimeGridSum_mod_six_two_thirds {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) :
    (dyadicPrimeGridSum (6 * M) N (2 * M)).re =
      -(1 / 2 : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  unfold dyadicPrimeGridSum
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
  have hp3 : 3 < p := lt_of_le_of_lt hN (mem_Ioc.mp hmem).1
  have hre_mul :
      ((Real.log p : ℂ) * ex ((p : ℝ) * ((2 * M : ℕ) : ℝ) / ((6 * M : ℕ) : ℝ))).re =
        Real.log p * (ex ((p : ℝ) / 3)).re := by
    have hdiv : (p : ℝ) * ((2 * M : ℕ) : ℝ) / ((6 * M : ℕ) : ℝ) = (p : ℝ) / 3 := by
      push_cast; field_simp [hMr]; ring
    rw [hdiv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_mul]
  let q : ℕ := p / 6
  have hcos_two_thirds : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hex_neg_half : (ex ((p : ℝ) / 3)).re = -(1 / 2 : ℝ) := by
    rcases prime_mod_six_eq_one_or_five hpr hp3 with h1 | h5
    · have hp_eq : p = 6 * q + 1 := by dsimp only [q]; omega
      have harg : (p : ℝ) / 3 = (1 / 3 : ℝ) + (((2 * q : ℕ) : ℤ) : ℝ) := by
        have hc : (p : ℝ) = 6 * (q : ℝ) + 1 := by exact_mod_cast hp_eq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_re,
        show 2 * Real.pi * (1 / 3 : ℝ) = 2 * Real.pi / 3 by ring, hcos_two_thirds]
    · have hp_eq : p = 6 * q + 5 := by dsimp only [q]; omega
      have harg : (p : ℝ) / 3 = (-1 / 3 : ℝ) + (((2 * q + 2 : ℕ) : ℤ) : ℝ) := by
        have hc : (p : ℝ) = 6 * (q : ℝ) + 5 := by exact_mod_cast hp_eq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_re,
        show 2 * Real.pi * (-1 / 3 : ℝ) = -(2 * Real.pi / 3) by ring,
        Real.cos_neg, hcos_two_thirds]
  rw [hex_neg_half]
  ring

private lemma sum_norm_sq_halfGridFourierSlice_eq {R' : ℕ} (hR'0 : 0 < R') (N : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ K ∈ range R', ‖halfGridFourierSlice R' N Q K‖ ^ 2 =
      (1 / (R' : ℝ)) *
        ∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
  have hR'r_pos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'0
  let f : ℕ → ℂ := fun r => if Q r then dyadicPrimeGridSum (2 * R') N r ^ 2 else 0
  let c : ℕ → ℂ := fun r => (starRingEnd ℂ) (f r) / (R' : ℂ)
  have hterm : ∀ K : ℕ,
      ‖halfGridFourierSlice R' N Q K‖ ^ 2 =
        Complex.normSq (∑ r ∈ range R', c r * ex ((r : ℝ) * (K : ℝ) / (R' : ℝ))) := by
    intro K
    unfold halfGridFourierSlice
    rw [Finset.sum_filter, ← RCLike.norm_conj, Complex.normSq_eq_norm_sq]
    congr 2
    rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [c, f]
    by_cases hq : Q r
    · rw [if_pos hq, if_pos hq, map_mul, conj_ex]
      have hex_eq : ex (- -((K : ℝ) * (r : ℝ) / (R' : ℝ))) = ex ((r : ℝ) * (K : ℝ) / (R' : ℝ)) := by
        congr 1; ring
      rw [hex_eq]; ring
    · simp [hq]
  rw [Finset.sum_congr rfl fun K _ => hterm K, sum_normSq_eq hR'0 le_rfl c]
  have hc_norm : ∀ r ∈ range R',
      Complex.normSq (c r) =
        (if Q r then ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 else 0) / ((R' : ℝ) ^ 2) := by
    intro r _
    dsimp only [c, f]
    rw [Complex.normSq_eq_norm_sq, norm_div, RingHomIsometric.norm_map, Complex.norm_natCast,
      div_pow]
    congr 1
    by_cases hq : Q r
    · rw [if_pos hq, if_pos hq, norm_pow]; ring
    · simp [hq]
  rw [Finset.sum_congr rfl hc_norm, ← Finset.sum_div, ← Finset.sum_filter]
  field_simp [hR'r_pos.ne']

/-- **Coherent mod-`6` minor-arc fourth-moment lower bound outside any purely Archimedean window
(`H < M`, `R' = 3 M`, `N ≥ 3`):**
both `r = M` and `r = 2 M` lie outside `isArchimedeanArc (3 * M) H` and carry full `±(1 / 2) ∑ log p`
spikes, forcing `(1 / (8 * (3 M))) (∑_{N < p ≤ 2 N} log p)⁴ ≤ ∑_{K < 3 M} ‖archimedeanMinorArcFourier (3 * M) N H K‖²`. -/
theorem archimedeanMinorArc_fourth_moment_ge_mod_six_spikes
    {N M H : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) (hHM : H < M) :
    (1 / (8 * ((3 * M : ℕ) : ℝ))) *
        (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 4 ≤
      ∑ K ∈ range (3 * M), ‖archimedeanMinorArcFourier (3 * M) N H K‖ ^ 2 := by
  have hR'0 : 0 < 3 * M := by omega
  unfold archimedeanMinorArcFourier
  rw [sum_norm_sq_halfGridFourierSlice_eq hR'0 N (fun r => ¬ isArchimedeanArc (3 * M) H r)]
  let L : ℝ := ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p
  have hL_nn : 0 ≤ L := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hpr : p.Prime := (mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
  have h2_6 : 2 * (3 * M) = 6 * M := by omega
  rw [h2_6]
  have hM_mem : M ∈ (range (3 * M)).filter (fun r => ¬ isArchimedeanArc (3 * M) H r) := by
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    unfold isArchimedeanArc
    omega
  have h2M_mem : 2 * M ∈ (range (3 * M)).filter (fun r => ¬ isArchimedeanArc (3 * M) H r) := by
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    unfold isArchimedeanArc
    omega
  have hne : M ≠ 2 * M := by omega
  let spikeSet : Finset ℕ := {M, 2 * M}
  have hsub : spikeSet ⊆ (range (3 * M)).filter (fun r => ¬ isArchimedeanArc (3 * M) H r) := by
    intro r hr
    simp only [spikeSet, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hM_mem
    · exact h2M_mem
  have hnorm1 : (1 / 16 : ℝ) * L ^ 4 ≤ ‖dyadicPrimeGridSum (6 * M) N M‖ ^ 4 := by
    have hre1 := re_dyadicPrimeGridSum_mod_six_third (N := N) (M := M) hN hM
    have hle : (1 / 2 : ℝ) * L ≤ ‖dyadicPrimeGridSum (6 * M) N M‖ := by
      dsimp only [L]
      rw [← hre1]
      exact Complex.re_le_norm _
    calc
      (1 / 16 : ℝ) * L ^ 4 = ((1 / 2 : ℝ) * L) ^ 4 := by ring
      _ ≤ ‖dyadicPrimeGridSum (6 * M) N M‖ ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
  have hnorm2 : (1 / 16 : ℝ) * L ^ 4 ≤ ‖dyadicPrimeGridSum (6 * M) N (2 * M)‖ ^ 4 := by
    have hre2 := re_dyadicPrimeGridSum_mod_six_two_thirds (N := N) (M := M) hN hM
    have hle : (1 / 2 : ℝ) * L ≤ ‖dyadicPrimeGridSum (6 * M) N (2 * M)‖ := by
      have hneg : (1 / 2 : ℝ) * L = -(dyadicPrimeGridSum (6 * M) N (2 * M)).re := by
        dsimp only [L]; linarith only [hre2]
      rw [hneg, ← Complex.neg_re]
      exact (Complex.re_le_norm _).trans_eq (norm_neg _)
    calc
      (1 / 16 : ℝ) * L ^ 4 = ((1 / 2 : ℝ) * L) ^ 4 := by ring
      _ ≤ ‖dyadicPrimeGridSum (6 * M) N (2 * M)‖ ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
  have hsum_ge :
      (1 / 8 : ℝ) * L ^ 4 ≤
        ∑ r ∈ (range (3 * M)).filter (fun r => ¬ isArchimedeanArc (3 * M) H r),
          ‖dyadicPrimeGridSum (6 * M) N r‖ ^ 4 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun r => ‖dyadicPrimeGridSum (6 * M) N r‖ ^ 4) (fun _ _ _ => by positivity)
    dsimp only [spikeSet] at h1
    rw [Finset.sum_pair hne] at h1
    linarith only [h1, hnorm1, hnorm2]
  have hm := mul_le_mul_of_nonneg_left hsum_ge
    (by positivity : (0 : ℝ) ≤ 1 / ((3 * M : ℕ) : ℝ))
  refine le_trans (le_of_eq ?_) hm
  dsimp only [L]
  ring

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.norm_archimedeanMajorArcFourier_step_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.archimedeanMinorArc_adjacent_jump_ge
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_minorArc_firstDiff_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.re_dyadicPrimeGridSum_mod_six_third
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.re_dyadicPrimeGridSum_mod_six_two_thirds
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.archimedeanMinorArc_fourth_moment_ge_mod_six_spikes
