import GaloisForLFunctions.LogarithmicChowla.LogarithmicChowlaTheorem
import GaloisForLFunctions.RHTower.Sieve.MertensSecond

/-!
# Exact Logarithmic-Chowla Shifted Filter Orthonormality and Partial-Fraction Logarithmic Reflection Blindness

Contrasting Tao's unconditional logarithmic two-point Chowla theorem
(`LogarithmicChowla.tendsto_logAvg_liouville_shift`) against logarithmic Binary Goldbach reflection
sums reveals why logarithmic averaging succeeds on shift correlations `λ(n) λ(n + h)` yet becomes
asymptotically blind to prime pairs and central pairs under additive reflection `n ↔ N - n`:

1. **Unconditional logarithmic-Chowla shifted filter orthonormality and `1 / 2` sign-disagreement
   density (`tendsto_logAvg_shifted_liouville_comb_sq`,
   `tendsto_logAvg_liouville_opposite_sign_half`):**
   For every `K : ℕ` and weight vector `c : ℕ → ℝ`,
   `logAvg (fun n => (∑_{j < K} c j * lam (n + j))²) x → ∑_{j < K} (c j)²` as `x → ∞`, and for
   every `h ≥ 1`, `logAvg (fun n => (1 - lam n * lam (n + h)) / 2) x → 1 / 2`.

2. **Exact symmetric partial-fraction reflection identity & double logarithmic blindness
   (`symmetric_reciprocal_goldbach_subsum_eq`, `abs_prime_pair_reciprocal_goldbach_subsum_le`,
   `abs_central_band_reciprocal_goldbach_le`, `liouville_goldbach_prime_dilation_shifts_target`):**
   On every reflection-invariant subset `P` of `Ico 1 N`,
   `N ∑_{n ∈ (Ico 1 N).filter P} f(n) f(N - n) / (n (N - n)) = 2 ∑_{n ∈ (Ico 1 N).filter P} f(n) f(N - n) / n`.
   Consequently, by Mertens' second theorem (`RHTower.Sieve.mertensS_le`), the entire prime-pair
   subsum `{1 ≤ n < N : n.Prime ∧ (N - n).Prime}` contributes at most
   `(log (log N) + mertensSecondUpperConst) / log N → 0` to the normalised logarithmic Goldbach
   functional, every central linear range `[⌈c N⌉₊, N)` contributes at most `(1 / c) / log N → 0`,
   and prime dilation `lam (p n) * lam (p N - p n) = lam n * lam (N - n)` shifts the additive target
   from `N` to the composite multiple `p N`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset Filter Topology GaloisForLFunctions.LogarithmicChowla _root_.RHTower.Sieve
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Logarithmic-Chowla Shifted Filter Orthonormality and `1 / 2` Sign-Change Density -/

private lemma logAvg_add (f g : ℕ → ℝ) (x : ℝ) :
    logAvg (fun n => f n + g n) x = logAvg f x + logAvg g x := by
  rw [logAvg, logAvg, logAvg, logSum_add, add_div]

private lemma logAvg_smul (a : ℝ) (f : ℕ → ℝ) (x : ℝ) :
    logAvg (fun n => a * f n) x = a * logAvg f x := by
  rw [logAvg, logAvg, logSum_smul, mul_div_assoc]

private lemma logAvg_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (x : ℝ) :
    logAvg (fun n => ∑ i ∈ s, f i n) x = ∑ i ∈ s, logAvg (f i) x := by
  rw [logAvg, logSum_sum, sum_div]
  rfl

private lemma tendsto_logAvg_shift_iff_zero {g : ℕ → ℝ} {B : ℝ} (hg : ∀ n, |g n| ≤ B)
    (ht : Tendsto (logAvg g) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (logAvg fun n => g (n + k)) atTop (𝓝 0) := by
  induction k with
  | zero =>
      simpa using ht
  | succ m ih =>
      have hdiff_zero :
          Tendsto (fun x => logAvg (fun n => g ((n + 1) + m)) x - logAvg (fun n => g (n + m)) x)
            atTop (𝓝 0) := by
        have hzero : Tendsto (fun x : ℝ => 3 * B / Real.log x) atTop (𝓝 0) := by
          simpa [mul_zero] using
            (tendsto_const_nhds (x := 3 * B)).mul (Real.tendsto_log_atTop.inv_tendsto_atTop)
        have hneg : Tendsto (fun x : ℝ => -(3 * B / Real.log x)) atTop (𝓝 0) := by
          simpa using hzero.neg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hzero ?_ ?_
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
          have hb := abs_logAvg_shift_sub_le (f := fun n => g (n + m)) (B := B)
            (fun n => hg (n + m)) hx1
          exact (abs_le.mp hb).1
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
          have hb := abs_logAvg_shift_sub_le (f := fun n => g (n + m)) (B := B)
            (fun n => hg (n + m)) hx1
          exact (abs_le.mp hb).2
      have hadd := ih.add hdiff_zero
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards with x
      have hfun : (fun n => g ((n + 1) + m)) = (fun n => g (n + (m + 1))) := by
        funext n; congr 1; omega
      rw [hfun]
      ring

private lemma tendsto_logAvg_lam_pair_ne {i j : ℕ} (hne : i ≠ j) :
    Tendsto (logAvg fun n => lam (n + i) * lam (n + j)) atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · set h : ℕ := j - i
    have hh : 0 < h := by omega
    have hbase := tendsto_logAvg_liouville_shift hh
    have hsh := tendsto_logAvg_shift_iff_zero (B := 1)
      (fun n => by rw [abs_mul]; exact mul_le_one₀ (abs_lam_le _) (abs_nonneg _) (abs_lam_le _))
      hbase i
    refine hsh.congr' ?_
    filter_upwards with x
    congr 1
    funext n
    rw [show n + i + h = n + j by omega]
  · set h : ℕ := i - j
    have hh : 0 < h := by omega
    have hbase := tendsto_logAvg_liouville_shift hh
    have hsh := tendsto_logAvg_shift_iff_zero (B := 1)
      (fun n => by rw [abs_mul]; exact mul_le_one₀ (abs_lam_le _) (abs_nonneg _) (abs_lam_le _))
      hbase j
    refine hsh.congr' ?_
    filter_upwards with x
    congr 1
    funext n
    rw [show n + j + h = n + i by omega, mul_comm]

/-- **Unconditional logarithmic-Chowla orthonormality of shifted Liouville linear filters:**
for every `K : ℕ` and every real weight sequence `c : ℕ → ℝ`,
`logAvg (fun n => (∑_{j < K} c j * lam (n + j))²) x → ∑_{j < K} (c j)²` as `x → ∞`. -/
theorem tendsto_logAvg_shifted_liouville_comb_sq (K : ℕ) (c : ℕ → ℝ) :
    Tendsto (logAvg fun n => (∑ j ∈ range K, c j * lam (n + j)) ^ 2)
      atTop (𝓝 (∑ j ∈ range K, (c j) ^ 2)) := by
  -- On every positive index `m ≥ 1` (all indices sampled by `logSum`), `(lam (m + j))² = 1`.
  set F : ℕ → ℝ := fun m =>
    (∑ j ∈ range K, (c j) ^ 2) +
      ∑ i ∈ range K, ∑ j ∈ (range K).erase i,
        (c i * c j) * (lam (m + i) * lam (m + j))
  have hlogAvg_eq : ∀ x : ℝ,
      logAvg (fun n => (∑ j ∈ range K, c j * lam (n + j)) ^ 2) x = logAvg F x := by
    intro x
    unfold logAvg logSum
    congr 1
    refine sum_congr rfl fun n _ => ?_
    congr 1
    dsimp only [F]
    rw [sq, sum_mul_sum]
    have hdiag_split : ∀ i ∈ range K,
        (∑ j ∈ range K, (c i * lam (n + 1 + i)) * (c j * lam (n + 1 + j))) =
          (c i) ^ 2 +
            ∑ j ∈ (range K).erase i, (c i * c j) * (lam (n + 1 + i) * lam (n + 1 + j)) := by
      intro i hi
      rw [← add_sum_erase _ _ hi]
      have hlam_sq : lam (n + 1 + i) * lam (n + 1 + i) = 1 := by
        rcases lam_eq_one_or (show n + 1 + i ≠ 0 by omega) with h1 | hm1
        · rw [h1]; ring
        · rw [hm1]; ring
      congr 1
      · calc
          (c i * lam (n + 1 + i)) * (c i * lam (n + 1 + i))
              = (c i) ^ 2 * (lam (n + 1 + i) * lam (n + 1 + i)) := by ring
          _ = (c i) ^ 2 := by rw [hlam_sq, mul_one]
      · refine sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl hdiag_split, sum_add_distrib]
  simp_rw [hlogAvg_eq]
  have hconst :
      Tendsto (logAvg fun _ => ∑ j ∈ range K, (c j) ^ 2)
        atTop (𝓝 (∑ j ∈ range K, (c j) ^ 2)) := by
    have h1 := (tendsto_const_nhds (x := ∑ j ∈ range K, (c j) ^ 2)).mul tendsto_logAvg_one
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards with x
    have hsm := logAvg_smul (∑ j ∈ range K, (c j) ^ 2) (fun _ => 1) x
    simpa [mul_one] using hsm.symm
  have hoff :
      Tendsto (logAvg fun m =>
          ∑ i ∈ range K, ∑ j ∈ (range K).erase i,
            (c i * c j) * (lam (m + i) * lam (m + j)))
        atTop (𝓝 0) := by
    have hrow : ∀ i ∈ range K,
        Tendsto (logAvg fun m =>
            ∑ j ∈ (range K).erase i, (c i * c j) * (lam (m + i) * lam (m + j)))
          atTop (𝓝 0) := by
      intro i _
      have hcol : ∀ j ∈ (range K).erase i,
          Tendsto (logAvg fun m => (c i * c j) * (lam (m + i) * lam (m + j)))
            atTop (𝓝 0) := by
        intro j hj
        have hne : i ≠ j := (ne_of_mem_erase hj).symm
        have hp := (tendsto_const_nhds (x := c i * c j)).mul (tendsto_logAvg_lam_pair_ne hne)
        rw [mul_zero] at hp
        refine hp.congr' ?_
        filter_upwards with x
        exact (logAvg_smul (c i * c j) (fun m => lam (m + i) * lam (m + j)) x).symm
      have hs := tendsto_finsetSum ((range K).erase i) hcol
      rw [sum_const_zero] at hs
      refine hs.congr' ?_
      filter_upwards with x
      exact (logAvg_sum ((range K).erase i)
        (fun j m => (c i * c j) * (lam (m + i) * lam (m + j))) x).symm
    have htot := tendsto_finsetSum (range K) hrow
    rw [sum_const_zero] at htot
    refine htot.congr' ?_
    filter_upwards with x
    exact (logAvg_sum (range K)
      (fun i m => ∑ j ∈ (range K).erase i, (c i * c j) * (lam (m + i) * lam (m + j))) x).symm
  have hcomb := hconst.add hoff
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards with x
  exact (logAvg_add (fun _ => ∑ j ∈ range K, (c j) ^ 2)
    (fun m => ∑ i ∈ range K, ∑ j ∈ (range K).erase i,
      (c i * c j) * (lam (m + i) * lam (m + j))) x).symm

/-- **Exact `1 / 2` logarithmic density of opposite-sign Liouville shifts (`h ≥ 1`):**
`logAvg (fun n => (1 - lam n * lam (n + h)) / 2) x → 1 / 2` as `x → ∞`. -/
theorem tendsto_logAvg_liouville_opposite_sign_half {h : ℕ} (hh : 0 < h) :
    Tendsto (logAvg fun n => (1 - lam n * lam (n + h)) / 2) atTop (𝓝 (1 / 2)) := by
  have h1 := tendsto_logAvg_one
  have h2 := tendsto_logAvg_liouville_shift hh
  have hdiff := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h1.sub h2)
  rw [sub_zero, mul_one] at hdiff
  refine hdiff.congr' ?_
  filter_upwards with x
  have hrw :
      (fun n => (1 - lam n * lam (n + h)) / 2) =
        (fun n => (1 / 2 : ℝ) * ((1 : ℝ) + (-1 : ℝ) * (lam n * lam (n + h)))) := by
    funext n; ring
  rw [hrw, logAvg_smul, logAvg_add, logAvg_smul]
  ring

/-! ## §2. Symmetric Partial-Fraction Reflection Identity and Double Logarithmic Blindness -/

/-- **Exact symmetric partial-fraction reflection identity on reflection-invariant subsets:**
for every `N ≥ 2`, every predicate `P` on `Ico 1 N` invariant under `n ↦ N - n`, and every
`f : ℕ → ℝ`,
`N ∑_{n ∈ (Ico 1 N).filter P} f(n) f(N - n) / (n (N - n)) = 2 ∑_{n ∈ (Ico 1 N).filter P} f(n) f(N - n) / n`. -/
theorem symmetric_reciprocal_goldbach_subsum_eq {N : ℕ} (_hN : 2 ≤ N)
    (P : ℕ → Prop) [DecidablePred P]
    (hsym : ∀ n ∈ Ico 1 N, P n ↔ P (N - n)) (f : ℕ → ℝ) :
    (N : ℝ) *
        ∑ n ∈ (Ico 1 N).filter P,
          (f n * f (N - n)) / ((n : ℝ) * ((N - n : ℕ) : ℝ)) =
      2 * ∑ n ∈ (Ico 1 N).filter P, (f n * f (N - n)) / (n : ℝ) := by
  set S := (Ico 1 N).filter P
  have hpf : ∀ n ∈ S,
      (N : ℝ) * ((f n * f (N - n)) / ((n : ℝ) * ((N - n : ℕ) : ℝ))) =
        (f n * f (N - n)) / (n : ℝ) + (f n * f (N - n)) / ((N - n : ℕ) : ℝ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have hNn_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - n by omega)
    have hsum_cast : (n : ℝ) + ((N - n : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (show n + (N - n) = N by omega)
    field_simp [hn_pos.ne', hNn_pos.ne']
    linarith [hsum_cast]
  rw [mul_sum, sum_congr rfl hpf, sum_add_distrib]
  have hrefl :
      ∑ n ∈ S, (f n * f (N - n)) / ((N - n : ℕ) : ℝ) =
        ∑ m ∈ S, (f m * f (N - m)) / (m : ℝ) := by
    refine sum_bij' (fun n _ => N - n) (fun m _ => N - m)
      (fun n hn => ?_) (fun m hm => ?_) (fun n hn => ?_) (fun m hm => ?_) (fun n hn => ?_)
    · obtain ⟨hn_ico, hPn⟩ := mem_filter.mp hn
      obtain ⟨h1, h2⟩ := mem_Ico.mp hn_ico
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, (hsym n hn_ico).mp hPn⟩
    · obtain ⟨hm_ico, hPm⟩ := mem_filter.mp hm
      obtain ⟨h1, h2⟩ := mem_Ico.mp hm_ico
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, (hsym m hm_ico).mp hPm⟩
    · have h2 := (mem_Ico.mp (mem_filter.mp hn).1).2
      omega
    · have h2 := (mem_Ico.mp (mem_filter.mp hm).1).2
      omega
    · have h2 := (mem_Ico.mp (mem_filter.mp hn).1).2
      rw [show N - (N - n) = n by omega, mul_comm (f n) (f (N - n))]
  rw [hrefl]
  ring

/-- **Mertens `O(log log N / log N)` vanishing of all prime-pair contributions:**
for every `f : ℕ → ℝ` with `|f n| ≤ 1` and every `N ≥ 3`, the entire prime-pair subsum in the
normalised symmetric reciprocal Binary Goldbach functional is bounded by
`(log (log N) + mertensSecondUpperConst) / log N`. -/
theorem abs_prime_pair_reciprocal_goldbach_subsum_le {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    {N : ℕ} (hN : 3 ≤ N) :
    |((N : ℝ) / (2 * Real.log (N : ℝ))) *
        ∑ n ∈ (Ico 1 N).filter (fun n => n.Prime ∧ (N - n).Prime),
          (f n * f (N - n)) / ((n : ℝ) * ((N - n : ℕ) : ℝ))| ≤
      (Real.log (Real.log (N : ℝ)) + mertensSecondUpperConst) / Real.log (N : ℝ) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set P : ℕ → Prop := fun n => n.Prime ∧ (N - n).Prime
  have hsym : ∀ n ∈ Ico 1 N, P n ↔ P (N - n) := by
    intro n hn
    have hlt := (mem_Ico.mp hn).2
    dsimp only [P]
    rw [show N - (N - n) = n by omega]
    exact and_comm
  have hid := symmetric_reciprocal_goldbach_subsum_eq (by omega : 2 ≤ N) P hsym f
  have hrew :
      ((N : ℝ) / (2 * Real.log (N : ℝ))) *
          ∑ n ∈ (Ico 1 N).filter P,
            (f n * f (N - n)) / ((n : ℝ) * ((N - n : ℕ) : ℝ)) =
        (∑ n ∈ (Ico 1 N).filter P, (f n * f (N - n)) / (n : ℝ)) / Real.log (N : ℝ) := by
    have hmul :
        ((N : ℝ) / (2 * Real.log (N : ℝ))) *
            ∑ n ∈ (Ico 1 N).filter P,
              (f n * f (N - n)) / ((n : ℝ) * ((N - n : ℕ) : ℝ)) =
          ((N : ℝ) *
              ∑ n ∈ (Ico 1 N).filter P,
                (f n * f (N - n)) / ((n : ℝ) * ((N - n : ℕ) : ℝ))) /
            (2 * Real.log (N : ℝ)) := by ring
    rw [hmul, hid]
    field_simp [hlogN_pos.ne']
  rw [hrew, abs_div, abs_of_pos hlogN_pos]
  refine div_le_div_of_nonneg_right ?_ hlogN_pos.le
  have hsub : (Ico 1 N).filter P ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hp_ico, hp_pr, _⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ico.mp hp_ico).2.le, hp_pr⟩
  calc
    |∑ n ∈ (Ico 1 N).filter P, (f n * f (N - n)) / (n : ℝ)|
        ≤ ∑ n ∈ (Ico 1 N).filter P, |(f n * f (N - n)) / (n : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Ico 1 N).filter P, (1 / (n : ℝ)) := by
          refine sum_le_sum fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1
          rw [abs_div, abs_of_pos hn_pos, abs_mul]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_one₀ (hf n) (abs_nonneg _) (hf (N - n))
    _ ≤ ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = mertensS N := rfl
    _ ≤ Real.log (Real.log (N : ℝ)) + mertensSecondUpperConst := by
          have hm := mertensS_le (show 2 ≤ N by omega)
          simpa [logLog] using hm

/-- **Central-band `O((1 / c) / log N)` logarithmic reflection blindness:**
for every `f : ℕ → ℝ` with `|f n| ≤ 1`, every `c ∈ (0, 1]`, and every `N ≥ 3` with `1 ≤ c N`,
the entire linear/dyadic central range `Ico ⌈c N⌉₊ N` contributes at most `(1 / c) / log N`. -/
theorem abs_central_band_reciprocal_goldbach_le {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    {c : ℝ} (hc0 : 0 < c) (_hc1 : c ≤ 1) {N : ℕ} (hN : 3 ≤ N) (hcN : 1 ≤ c * (N : ℝ)) :
    |(1 / Real.log (N : ℝ)) *
        ∑ n ∈ Ico ⌈c * (N : ℝ)⌉₊ N, (f n * f (N - n)) / (n : ℝ)| ≤
      (1 / c) / Real.log (N : ℝ) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [one_div_mul_eq_div, abs_div, abs_of_pos hlogN_pos]
  refine div_le_div_of_nonneg_right ?_ hlogN_pos.le
  calc
    |∑ n ∈ Ico ⌈c * (N : ℝ)⌉₊ N, (f n * f (N - n)) / (n : ℝ)|
        ≤ ∑ n ∈ Ico ⌈c * (N : ℝ)⌉₊ N, |(f n * f (N - n)) / (n : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ico ⌈c * (N : ℝ)⌉₊ N, (1 / (c * (N : ℝ))) := by
          refine sum_le_sum fun n hn => ?_
          have hn_ge : c * (N : ℝ) ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (mem_Ico.mp hn).1)
          have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one (hcN.trans hn_ge)
          rw [abs_div, abs_of_pos hn_pos, abs_mul]
          have hnum : |f n| * |f (N - n)| ≤ 1 :=
            mul_le_one₀ (hf n) (abs_nonneg _) (hf (N - n))
          calc
            (|f n| * |f (N - n)|) / (n : ℝ) ≤ 1 / (n : ℝ) :=
              div_le_div_of_nonneg_right hnum hn_pos.le
            _ ≤ 1 / (c * (N : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hn_ge
    _ = (((N - ⌈c * (N : ℝ)⌉₊ : ℕ) : ℝ)) * (1 / (c * (N : ℝ))) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (1 / (c * (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le N ⌈c * (N : ℝ)⌉₊
    _ = 1 / c := by field_simp [hc0.ne', hN_pos.ne']

/-- **Prime-dilation target-shift identity for Binary Goldbach Liouville pairs:**
for every prime `p` and `n ≤ N`, `lam (p * n) * lam (p * N - p * n) = lam n * lam (N - n)`,
shifting the additive reflection target from `N` to the composite multiple `p * N`. -/
theorem liouville_goldbach_prime_dilation_shifts_target {p n N : ℕ}
    (hp : p.Prime) (_hn : n ≤ N) :
    lam (p * n) * lam (p * N - p * n) = lam n * lam (N - n) := by
  rw [← Nat.mul_sub_left_distrib p N n, lam_mul, lam_mul, lam_prime hp]
  ring

#print axioms tendsto_logAvg_shifted_liouville_comb_sq
#print axioms tendsto_logAvg_liouville_opposite_sign_half
#print axioms symmetric_reciprocal_goldbach_subsum_eq
#print axioms abs_prime_pair_reciprocal_goldbach_subsum_le
#print axioms abs_central_band_reciprocal_goldbach_le
#print axioms liouville_goldbach_prime_dilation_shifts_target

end
end GaloisForLFunctions.Goldbach.Parity
