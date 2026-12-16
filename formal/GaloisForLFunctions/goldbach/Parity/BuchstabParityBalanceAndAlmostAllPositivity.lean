import GaloisForLFunctions.goldbach.Parity.OneSidedDivisorMinorant
import GaloisForLFunctions.goldbach.CircleMethod.GoldbachExceptionalSetEngine
import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingCharacterPrimes

/-!
# Cutoff-Invariant Buchstab Linear-Sieve Parity Balance, Ambient Positivity, and Almost-All Target Positivity

This module resolves the quantitative sieve-parity balance and almost-all target positivity of the
cubic-rough Buchstab prime minorant `cubicRoughBuchstabWeight N z`:

1. **Exact `α`-invariant Jurkat–Richert linear-sieve parity balance and composite-measure
   nonpositivity** (`buchstab_linear_sieve_balance_eq`,
   `buchstab_linear_sieve_balance_neg_of_lt_one`, `buchstab_linear_sieve_balance_eq_zero_at_one`,
   `sum_composite_measure_cubicRoughBuchstabWeight_eq`,
   `sum_composite_measure_cubicRoughBuchstabWeight_nonpos`):
   - for `1 / 2 < θ ≤ 1` and `0 < α ≤ 1 / 2`, subtracting the prime-shell linear-sieve upper-bound
     integral `∫_α^{1/2} 2 / (β (θ - β)) dβ` from the linear-sieve lower-bound main term
     `(2 / θ) log((θ - α) / α)` cancels `α` identically, leaving `(2 / θ) log(2 θ - 1)`, which is
     strictly negative for `1 / 2 < θ < 1` and hits `0` at `θ = 1`;
   - on `(N, 2 N]` (`2 N < z^3`, `z ≤ ⌊√(2 N)⌋ + 1`), every nonnegative measure `ν` vanishing on
     primes satisfies `∑_{N < n ≤ 2 N} ν(n) B_{N, z}(n) = -∑_{n narrow-shell} ν(n) ≤ 0`.

2. **Narrow-shell semiprime `O(N / (log N)^2)` octave bound and ambient dyadic positivity**
   (`card_narrowShellSemiprimes_Ioc_le_sq_shellPrimes`,
   `eventually_card_narrowShellSemiprimes_Ioc_le`,
   `eventually_sum_Ioc_cubicRoughBuchstabWeight_pos`):
   every narrow-shell semiprime `n = q₁ q₂ ∈ (N, 2 N]` injects into ordered pairs of primes in
   `(⌊√(N / 2)⌋, ⌊√(2 N)⌋]`, giving `≤ 81 N / (log N)^2` narrow-shell semiprimes on `(N, 2 N]` and
   `∑_{N < n ≤ 2 N} B_{N, z}(n) ≥ N / (4 log(2 N)) > 0` unconditionally for all large `N`.

3. **Aggregate `O(N^2 / (log N)^3)` narrow-shell defect and unconditional almost-all target
   positivity** (`eventually_sum_dyadicBlock_narrowShellDefect_le`,
   `eventually_almost_all_dyadic_cubicRoughBuchstab_pos`):
   across `𝓜_N = {M < 5 N : Even M, 5 N ≤ 2 M ≤ 7 N}`, the narrow-shell defect sums to at most
   `1377 N^2 / (log N)^3`, and all even targets `M ∈ 𝓜_N` outside at most `265000 N / log N`
   exceptions satisfy `∑_{p ∈ W_{M, N}} B_{N, z}(M - p) ≥ N / (48 (log(2 N))^2) > 0` uniformly in
   every admissible `z`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset Filter MeasureTheory Complex
open GaloisForLFunctions.Goldbach.CircleMethod
open GaloisForLFunctions.Goldbach.MajorArcs
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open scoped BigOperators Classical Topology

noncomputable section
set_option autoImplicit false

/-! ## §1. Cutoff-Invariant Linear-Sieve Parity Balance and Composite-Measure Nonpositivity -/

/-- **Exact `α`-Invariant Jurkat–Richert Linear-Sieve Parity Balance:**
for every level-of-distribution exponent `1 / 2 < θ ≤ 1` and sifting exponent `0 < α ≤ 1 / 2`,
`(2 / θ) log((θ - α) / α) - ∫_α^{1 / 2} 2 / (β (θ - β)) dβ = (2 / θ) log(2 θ - 1)`. -/
theorem buchstab_linear_sieve_balance_eq
    {θ α : ℝ} (hθ_lo : 1 / 2 < θ) (_hθ_hi : θ ≤ 1) (hα_lo : 0 < α) (hα_hi : α ≤ 1 / 2) :
    (2 / θ) * Real.log ((θ - α) / α) -
        (∫ β in α..(1 / 2 : ℝ), 2 / (β * (θ - β))) =
      (2 / θ) * Real.log (2 * θ - 1) := by
  have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ_lo
  let F : ℝ → ℝ := fun β => (2 / θ) * (Real.log β - Real.log (θ - β))
  have hderiv : ∀ β ∈ Set.uIcc α (1 / 2 : ℝ),
      HasDerivAt F (2 / (β * (θ - β))) β := by
    intro β hβ
    rw [Set.uIcc_of_le hα_hi] at hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le hα_lo hβ.1
    have hθβ_pos : 0 < θ - β := by linarith [hβ.2]
    have hd1 : HasDerivAt Real.log (1 / β) β := by
      simpa only [one_div] using Real.hasDerivAt_log hβ_pos.ne'
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (θ - t)) (-1 / (θ - β)) β := by
      have hsub : HasDerivAt (fun t : ℝ => θ - t) (-1) β := by
        simpa using (hasDerivAt_const β θ).sub (hasDerivAt_id β)
      have hcomp := hsub.log hθβ_pos.ne'
      exact hcomp
    have hfull := (hd1.sub hd2).const_mul (2 / θ)
    have hsimp : (2 / θ) * (1 / β - (-1 / (θ - β))) = 2 / (β * (θ - β)) := by
      field_simp [hθ_pos.ne', hβ_pos.ne', hθβ_pos.ne']
      ring
    rwa [hsimp] at hfull
  have hint : IntervalIntegrable (fun β : ℝ => 2 / (β * (θ - β))) volume α (1 / 2 : ℝ) := by
    refine (ContinuousOn.div continuousOn_const
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_).intervalIntegrable
    intro β hβ
    rw [Set.uIcc_of_le hα_hi] at hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le hα_lo hβ.1
    have hθβ_pos : 0 < θ - β := by linarith [hβ.2]
    exact (mul_pos hβ_pos hθβ_pos).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hθα_pos : 0 < θ - α := by linarith
  have hθhalf_pos : 0 < θ - 1 / 2 := by linarith
  have h2θ1_pos : 0 < 2 * θ - 1 := by linarith
  rw [Real.log_div hθα_pos.ne' hα_lo.ne']
  have hlog_2θ1 : Real.log (2 * θ - 1) = Real.log (θ - 1 / 2) - Real.log (1 / 2 : ℝ) := by
    have hrew : 2 * θ - 1 = (θ - 1 / 2) / (1 / 2 : ℝ) := by ring
    rw [hrew, Real.log_div hθhalf_pos.ne' (by norm_num)]
  rw [hlog_2θ1]
  ring

/-- **Strict Sub-Elliott–Halberstam Buchstab Linear-Sieve Deficit:**
for every `1 / 2 < θ < 1` and `0 < α ≤ 1 / 2`, the Jurkat–Richert linear-sieve balance on the
cubic-rough Buchstab sum is strictly negative. -/
theorem buchstab_linear_sieve_balance_neg_of_lt_one
    {θ α : ℝ} (hθ_lo : 1 / 2 < θ) (hθ_lt : θ < 1) (hα_lo : 0 < α) (hα_hi : α ≤ 1 / 2) :
    (2 / θ) * Real.log ((θ - α) / α) -
      (∫ β in α..(1 / 2 : ℝ), 2 / (β * (θ - β))) < 0 := by
  rw [buchstab_linear_sieve_balance_eq hθ_lo hθ_lt.le hα_lo hα_hi]
  have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ_lo
  have hlog_neg : Real.log (2 * θ - 1) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (div_pos zero_lt_two hθ_pos) hlog_neg

/-- **Exact Zero Linear-Sieve Balance at Elliott–Halberstam (`θ = 1`):**
at `θ = 1`, the Jurkat–Richert linear-sieve balance vanishes identically for every `0 < α ≤ 1 / 2`. -/
theorem buchstab_linear_sieve_balance_eq_zero_at_one
    {α : ℝ} (hα_lo : 0 < α) (hα_hi : α ≤ 1 / 2) :
    (2 / (1 : ℝ)) * Real.log (((1 : ℝ) - α) / α) -
      (∫ β in α..(1 / 2 : ℝ), 2 / (β * ((1 : ℝ) - β))) = 0 := by
  rw [buchstab_linear_sieve_balance_eq (by norm_num) le_rfl hα_lo hα_hi]
  norm_num

/-- **Composite / Parity-Measure Identity on `(N, 2 N]`:**
any weight `ν : ℕ → ℝ` vanishing on primes pairs against `cubicRoughBuchstabWeight N z` to
`-∑_{N < n ≤ 2 N, IsNarrowShellSemiprime N z n} ν(n)`. -/
theorem sum_composite_measure_cubicRoughBuchstabWeight_eq
    {N z : ℕ} (hN : 1 ≤ N) (hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3)
    {ν : ℕ → ℝ} (hν_prime : ∀ p : ℕ, p.Prime → ν p = 0) :
    (∑ n ∈ Finset.Ioc N (2 * N), ν n * cubicRoughBuchstabWeight N z n) =
      -(∑ n ∈ (Finset.Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z), ν n) := by
  rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rcases Finset.mem_Ioc.mp hn with ⟨hlo, hhi⟩
  rw [cubicRoughBuchstabWeight_eq hN hz_hi hz_cube hlo hhi]
  by_cases hp : n.Prime
  · have hnot_semi : ¬ IsNarrowShellSemiprime N z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
      exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hp
    rw [hν_prime n hp, if_neg hnot_semi, zero_mul, neg_zero]
  · rw [if_neg hp]
    by_cases hs : IsNarrowShellSemiprime N z n
    · simp [hs]
    · simp [hs]

/-- **Composite / Even-`Ω` Parity-Measure Nonpositivity:**
for every nonnegative measure `ν ≥ 0` on `(N, 2 N]` vanishing on primes,
`∑_{N < n ≤ 2 N} ν(n) cubicRoughBuchstabWeight N z n ≤ 0`. -/
theorem sum_composite_measure_cubicRoughBuchstabWeight_nonpos
    {N z : ℕ} (hN : 1 ≤ N) (hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3)
    {ν : ℕ → ℝ} (hν_nn : ∀ n : ℕ, 0 ≤ ν n) (hν_prime : ∀ p : ℕ, p.Prime → ν p = 0) :
    (∑ n ∈ Finset.Ioc N (2 * N), ν n * cubicRoughBuchstabWeight N z n) ≤ 0 := by
  rw [sum_composite_measure_cubicRoughBuchstabWeight_eq hN hz_hi hz_cube hν_prime]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun n _ => hν_nn n)

/-! ## §2. Narrow-Shell Semiprime `O(N / (log N)^2)` Octave Bound and Ambient Dyadic Positivity -/

/-- Prime octave `(⌊√(N / 2)⌋, ⌊√(2 N)⌋]` containing both prime factors of every narrow-shell
semiprime on `(N, 2 N]`. -/
def narrowShellPrimeOctave (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (Nat.sqrt (N / 2)) (Nat.sqrt (2 * N))).filter Nat.Prime

/-- **Combinatorial Octave Injection for Narrow-Shell Semiprimes:**
for all `N, z : ℕ`, the number of narrow-shell semiprimes in `(N, 2 N]` is at most
`(narrowShellPrimeOctave N).card ^ 2`. -/
theorem card_narrowShellSemiprimes_Ioc_le_sq_shellPrimes (N z : ℕ) :
    ((Finset.Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)).card ≤
      (narrowShellPrimeOctave N).card ^ 2 := by
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun n : ℕ => (n.minFac, n / n.minFac)) ?_ ?_
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIoc, q₁, q₂, hq₁, hq₂, _, h12, h2D, hmul⟩
    rcases Finset.mem_Ioc.mp hnIoc with ⟨hNn, _⟩
    -- Identify `n.minFac = q₁` and `n / n.minFac = q₂`
    have hmin_eq : n.minFac = q₁ := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd hq₁.two_le ⟨q₂, hmul⟩
      · have hmp : n.minFac.Prime := Nat.minFac_prime (by nlinarith [hq₁.two_le, hq₂.two_le])
        have hdvd : n.minFac ∣ q₁ * q₂ := hmul ▸ Nat.minFac_dvd n
        rcases hmp.dvd_mul.mp hdvd with h1 | h2
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hq₁).mp h1)
        · exact h12.le.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hq₂).mp h2).symm)
    have hdiv_eq : n / n.minFac = q₂ := by
      rw [hmin_eq, hmul, Nat.mul_div_cancel_left q₂ hq₁.pos]
    rw [hmin_eq, hdiv_eq]
    have hlo_q1 : Nat.sqrt (N / 2) < q₁ := by
      have hN2q1 : N < 2 * q₁ ^ 2 := narrowShellSemiprime_lower_bound h2D (hmul ▸ hNn)
      have hs_sq : Nat.sqrt (N / 2) * Nat.sqrt (N / 2) ≤ N / 2 := Nat.sqrt_le (N / 2)
      have h2s_sq : 2 * (Nat.sqrt (N / 2) * Nat.sqrt (N / 2)) ≤ N := by omega
      by_contra hle
      push_neg at hle
      have hq1_sq : q₁ ^ 2 ≤ Nat.sqrt (N / 2) * Nat.sqrt (N / 2) := by
        rw [sq]; exact Nat.mul_le_mul hle hle
      omega
    have hq1_mem : q₁ ∈ narrowShellPrimeOctave N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo_q1, h12.le.trans h2D⟩, hq₁⟩
    have hq2_mem : q₂ ∈ narrowShellPrimeOctave N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo_q1.trans h12, h2D⟩, hq₂⟩
    exact Finset.mem_product.mpr ⟨hq1_mem, hq2_mem⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Prod.mk.injEq] at heq
    have hd₁ : n₁.minFac ∣ n₁ := Nat.minFac_dvd n₁
    have hd₂ : n₂.minFac ∣ n₂ := Nat.minFac_dvd n₂
    calc
      n₁ = n₁.minFac * (n₁ / n₁.minFac) := (Nat.mul_div_cancel' hd₁).symm
      _ = n₂.minFac * (n₂ / n₂.minFac) := congrArg₂ (· * ·) heq.1 heq.2
      _ = n₂ := Nat.mul_div_cancel' hd₂

private lemma sum_Ioc_primeLog_eq_theta_sub (A B : ℕ) (hAB : A ≤ B) :
    (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ)) =
      Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ) := by
  have htheta : ∀ k : ℕ,
      Chebyshev.theta (k : ℝ) = ∑ n ∈ Finset.Icc 0 k, if n.Prime then Real.log (n : ℝ) else 0 := by
    intro k
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
  rw [htheta B, htheta A,
    ← Finset.add_sum_Ioc_eq_sum_Icc (f := fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0) hAB,
    add_sub_cancel_left, Finset.sum_filter]

private lemma tendsto_chebyshevTheta_div :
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
    calc
      |Chebyshev.theta x - x| / x
        ≤ (Cθ * x ^ stage2Exponent * x ^ (2 / 160000 : ℝ)) / x := by
          refine div_le_div_of_nonneg_right ?_ hx_pos.le
          exact hst.trans (mul_le_mul_of_nonneg_left hlog_sq
            (mul_nonneg hCθ_nn (Real.rpow_nonneg hx_pos.le _)))
      _ = Cθ * (x ^ (139987 / 160000 : ℝ) * x ^ (2 / 160000 : ℝ) / x ^ (1 : ℝ)) := by
          unfold stage2Exponent
          rw [Real.rpow_one]
          ring
      _ = Cθ * x ^ (-(20011 / 160000 : ℝ)) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos]
          norm_num
  rw [Metric.tendsto_nhds] at hzero ⊢
  intro ε hε
  filter_upwards [hzero ε hε, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hx0.le)] at hx
  rw [Real.dist_eq]
  have hsub : Chebyshev.theta x / x - 1 = (Chebyshev.theta x - x) / x := by
    field_simp [hx0.ne']
  rwa [hsub, abs_div, abs_of_pos hx0]

/-- **Quantitative `O(N / (log N)^2)` Narrow-Shell Semiprime Octave Bound:**
eventually for all `N : ℕ` and every `z : ℕ`,
`#((Ioc N (2 N)).filter (IsNarrowShellSemiprime N z)) ≤ 81 N / (log N)^2`. -/
theorem eventually_card_narrowShellSemiprimes_Ioc_le :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℕ,
      (((Finset.Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)).card : ℝ) ≤
        81 * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
  have hev_theta : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ 2 * x := by
    filter_upwards [(tendsto_chebyshevTheta_div.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))),
      eventually_gt_atTop (0 : ℝ)] with x hlt hx0
    linarith [(div_lt_iff₀ hx0).mp hlt]
  obtain ⟨Xθ, hXθ⟩ := eventually_atTop.mp hev_theta
  let N₀ : ℕ := max 64 (2 * (Nat.ceil (max 1 Xθ) + 1) ^ 2)
  refine eventually_atTop.mpr ⟨N₀, fun N hN z => ?_⟩
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  -- Show `Xθ ≤ (Nat.sqrt (2 * N) : ℝ)`
  have hsqrt2N_ge : Xθ ≤ (Nat.sqrt (2 * N) : ℝ) := by
    let M : ℕ := Nat.ceil (max 1 Xθ) + 1
    have hM_sq : M * M ≤ 2 * N := by
      have h1 : 2 * M ^ 2 ≤ N := (le_max_right 64 _).trans hN
      nlinarith
    have hM_le_sqrt : M ≤ Nat.sqrt (2 * N) := Nat.le_sqrt.mpr hM_sq
    have hX_le_M : Xθ ≤ (M : ℝ) := by
      dsimp only [M]
      have h1 : Xθ ≤ max 1 Xθ := le_max_right 1 Xθ
      have h2 : max 1 Xθ ≤ (Nat.ceil (max 1 Xθ) : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    exact hX_le_M.trans (by exact_mod_cast hM_le_sqrt)
  -- Bound `(narrowShellPrimeOctave N).card ≤ 9 * √N / log N`
  have hshell_le : ((narrowShellPrimeOctave N).card : ℝ) ≤
      9 * Real.sqrt (N : ℝ) / Real.log (N : ℝ) := by
    -- Every `q ∈ narrowShellPrimeOctave N` satisfies `q^3 ≥ N` (for `N ≥ 64`)
    have hq_cube : ∀ q ∈ narrowShellPrimeOctave N, (N : ℝ) ≤ (q : ℝ) ^ (3 : ℕ) := by
      intro q hq
      have hq_gt : Nat.sqrt (N / 2) < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hq_ge : Nat.sqrt (N / 2) + 1 ≤ q := hq_gt
      have hgt_N2 : N / 2 < (Nat.sqrt (N / 2) + 1) ^ 2 := by
        rw [sq]
        exact Nat.lt_succ_sqrt (N / 2)
      have h2q2 : N < 2 * q ^ 2 := by
        have hsq_le : (Nat.sqrt (N / 2) + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
        omega
      -- Since `N ≥ 64`, `q ≥ √32 + 1 = 6 ≥ 2`, and `2 ≤ q` gives `2 q^2 ≤ q^3`!
      have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.two_le
      have hNq3 : N ≤ q ^ 3 := by
        have : 2 * q ^ 2 ≤ q ^ 3 := by
          calc
            2 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hq2
            _ = q ^ 3 := by ring
        omega
      exact_mod_cast hNq3
    have hlog_lower :
        ((1 / 3 : ℝ) * Real.log (N : ℝ)) * ((narrowShellPrimeOctave N).card : ℝ) ≤
          ∑ q ∈ narrowShellPrimeOctave N, Real.log (q : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hq).2.pos
      have hlog3 := Real.log_le_log hNR_pos (hq_cube q hq)
      rw [Real.log_pow] at hlog3
      norm_num at hlog3
      linarith
    have hsum_le_theta :
        (∑ q ∈ narrowShellPrimeOctave N, Real.log (q : ℝ)) ≤
          Chebyshev.theta ((Nat.sqrt (2 * N) : ℕ) : ℝ) := by
      unfold narrowShellPrimeOctave
      have hle_ab : Nat.sqrt (N / 2) ≤ Nat.sqrt (2 * N) :=
        Nat.sqrt_le_sqrt (by omega)
      rw [sum_Ioc_primeLog_eq_theta_sub _ _ hle_ab]
      have hth_nn : 0 ≤ Chebyshev.theta ((Nat.sqrt (N / 2) : ℕ) : ℝ) := by
        rw [Chebyshev.theta_eq_sum_Icc]
        exact Finset.sum_nonneg fun p hp =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      linarith
    have hsqrt_le : ((Nat.sqrt (2 * N) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
      have hsq : (Nat.sqrt (2 * N) : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
        have hn : Nat.sqrt (2 * N) * Nat.sqrt (2 * N) ≤ 2 * N := Nat.sqrt_le (2 * N)
        have hc : ((Nat.sqrt (2 * N) * Nat.sqrt (2 * N) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
          exact_mod_cast hn
        simpa [sq] using hc
      have hrhs_sq : 2 * (N : ℝ) ≤ ((3 / 2 : ℝ) * Real.sqrt (N : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hNR_pos.le]
        nlinarith
      have htot := hsq.trans hrhs_sq
      nlinarith [sq_nonneg ((Nat.sqrt (2 * N) : ℝ) - (3 / 2 : ℝ) * Real.sqrt (N : ℝ)),
        Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (Nat.sqrt (2 * N))]
    have htheta_le :
        Chebyshev.theta ((Nat.sqrt (2 * N) : ℕ) : ℝ) ≤ 3 * Real.sqrt (N : ℝ) := by
      calc
        Chebyshev.theta ((Nat.sqrt (2 * N) : ℕ) : ℝ)
          ≤ 2 * ((Nat.sqrt (2 * N) : ℕ) : ℝ) := hXθ _ hsqrt2N_ge
        _ ≤ 2 * ((3 / 2 : ℝ) * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le zero_le_two
        _ = 3 * Real.sqrt (N : ℝ) := by ring
    rw [le_div_iff₀ hlogN_pos]
    nlinarith [hlog_lower, hsum_le_theta, htheta_le]
  have hcard := card_narrowShellSemiprimes_Ioc_le_sq_shellPrimes N z
  have hcardR :
      (((Finset.Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)).card : ℝ) ≤
        ((narrowShellPrimeOctave N).card : ℝ) ^ 2 := by exact_mod_cast hcard
  calc
    (((Finset.Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)).card : ℝ)
      ≤ ((narrowShellPrimeOctave N).card : ℝ) ^ 2 := hcardR
    _ ≤ (9 * Real.sqrt (N : ℝ) / Real.log (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hshell_le 2
    _ = 81 * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hNR_pos.le]
        norm_num

/-- **Unconditional Ambient Dyadic Positivity of the Cubic-Rough Buchstab Minorant:**
eventually for all `N : ℕ` and every `z : ℕ` satisfying `z ≤ ⌊√(2 N)⌋ + 1` and `2 N < z^3`,
`∑_{n ∈ Ioc N (2 N)} cubicRoughBuchstabWeight N z n ≥ N / (4 log(2 N)) > 0`. -/
theorem eventually_sum_Ioc_cubicRoughBuchstabWeight_pos :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℕ,
      z ≤ Nat.sqrt (2 * N) + 1 → 2 * N < z ^ 3 →
        (N : ℝ) / (4 * Real.log (2 * (N : ℝ))) ≤
          ∑ n ∈ Finset.Ioc N (2 * N), cubicRoughBuchstabWeight N z n := by
  have hev_lo : ∀ᶠ x : ℝ in atTop, (7 / 8 : ℝ) * x ≤ Chebyshev.theta x := by
    filter_upwards [tendsto_chebyshevTheta_div.eventually
      (lt_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num)),
      eventually_gt_atTop (0 : ℝ)] with x hgt hx0
    linarith [(lt_div_iff₀ hx0).mp hgt]
  have hev_hi : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ (9 / 8 : ℝ) * x := by
    filter_upwards [tendsto_chebyshevTheta_div.eventually
      (gt_mem_nhds (show (1 : ℝ) < 9 / 8 by norm_num)),
      eventually_gt_atTop (0 : ℝ)] with x hlt hx0
    linarith [(div_lt_iff₀ hx0).mp hlt]
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
  filter_upwards [eventually_card_narrowShellSemiprimes_Ioc_le,
    eventually_ge_atTop (max 64 (Nat.ceil (max 1 X₁) + 1)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 650] with
    N hsemi hN0 hlog650 z hz_hi hz_cube
  have hN1 : 1 ≤ N := le_trans (by omega) ((le_max_left 64 _).trans hN0)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hX₁_le_N : X₁ ≤ (N : ℝ) := by
    have h1 : X₁ ≤ max 1 X₁ := le_max_right 1 X₁
    have h2 : max 1 X₁ ≤ (Nat.ceil (max 1 X₁) : ℝ) := Nat.le_ceil _
    have h3 : Nat.ceil (max 1 X₁) + 1 ≤ N := (le_max_right 64 _).trans hN0
    have h3R : ((Nat.ceil (max 1 X₁) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
    push_cast at h3R
    linarith
  have hX₁_le_2N : X₁ ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith
  -- Evaluate `∑_{n ∈ Ioc N (2 N)} B_{N, z}(n) = #(primes in (N, 2 N]) - #(narrow-shell in (N, 2 N])`
  have hsum_eq :
      (∑ n ∈ Finset.Ioc N (2 * N), cubicRoughBuchstabWeight N z n) =
        ((((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℕ) : ℝ) -
          ((((Finset.Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)).card : ℕ) : ℝ) := by
    have hcongr :
        (∑ n ∈ Finset.Ioc N (2 * N), cubicRoughBuchstabWeight N z n) =
          ∑ n ∈ Finset.Ioc N (2 * N),
            ((if n.Prime then (1 : ℝ) else 0) -
              (if IsNarrowShellSemiprime N z n then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_Ioc.mp hn with ⟨hlo, hhi⟩
      exact cubicRoughBuchstabWeight_eq hN1 hz_hi hz_cube hlo hhi
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  rw [hsum_eq]
  -- Lower-bound `#((Ioc N (2 N)).filter Nat.Prime) ≥ (5 / 8) N / log(2 N)`
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) :=
    Real.log_pos (by linarith)
  have hprime_lo :
      (5 / 8 : ℝ) * (N : ℝ) / Real.log (2 * (N : ℝ)) ≤
        ((((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlog2N_pos]
    have htheta_diff :
        (5 / 8 : ℝ) * (N : ℝ) ≤
          ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [sum_Ioc_primeLog_eq_theta_sub N (2 * N) (by omega)]
      have hlo2N := (hX₁ ((2 * N : ℕ) : ℝ) hX₁_le_2N).1
      have hhiN := (hX₁ (N : ℝ) hX₁_le_N).2
      push_cast at hlo2N
      linarith
    have hsum_ub :
        (∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ)) ≤
          ((((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) := by
      calc
        ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ)
          ≤ ∑ _p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (2 * (N : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
            have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by
              exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
            exact Real.log_le_log hp_pos hp_le
        _ = ((((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    exact htheta_diff.trans hsum_ub
  -- Upper-bound `81 N / (log N)^2 ≤ (3 / 8) N / log(2 N)` for `log N ≥ 650`
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul two_ne_zero hNR_pos.ne']
    have : Real.log 2 ≤ Real.log (N : ℝ) := by linarith [Real.log_two_lt_d9]
    linarith
  have hsemi_small :
      81 * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (3 / 8 : ℝ) * (N : ℝ) / Real.log (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ (pow_pos hlogN_pos 2) hlog2N_pos]
    have hmul1 :
        81 * (N : ℝ) * Real.log (2 * (N : ℝ)) ≤ 162 * (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith
    have hmul2 :
        162 * (N : ℝ) * Real.log (N : ℝ) ≤ (3 / 8 : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
      rw [sq]
      nlinarith [mul_nonneg hNR_pos.le hlogN_pos.le]
    exact hmul1.trans hmul2
  have hsemi_z := (hsemi z).trans hsemi_small
  linarith

/-! ## §3. Aggregate `O(N^2 / (log N)^3)` Narrow-Shell Defect and Almost-All Target Positivity -/

/-- Dyadic even target block `𝓜_N = {M < 5 N : Even M, 5 N ≤ 2 M ≤ 7 N}`. -/
def dyadicEvenTargetBlock (N : ℕ) : Finset ℕ :=
  (Finset.range (5 * N)).filter (fun M : ℕ => Even M ∧ 5 * N ≤ 2 * M ∧ 2 * M ≤ 7 * N)

private lemma eventually_card_primes_lt_four_mul_le :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.range (4 * N)).filter Nat.Prime).card : ℝ) ≤
        17 * (N : ℝ) / Real.log (N : ℝ) := by
  have hev_theta : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ 2 * x := by
    filter_upwards [tendsto_chebyshevTheta_div.eventually
      (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      eventually_gt_atTop (0 : ℝ)] with x hlt hx0
    linarith [(div_lt_iff₀ hx0).mp hlt]
  obtain ⟨Xθ, hXθ⟩ := eventually_atTop.mp hev_theta
  have h_o := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (c := (1 : ℝ)) one_pos
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
    eventually_ge_atTop (max 16 (Nat.ceil (max 1 Xθ) + 1))] with N hlog hN0
  have hN16 : 16 ≤ N := (le_max_left 16 _).trans hN0
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogN_pos.le,
    abs_of_nonneg (Real.rpow_nonneg hNR_pos.le _)] at hlog
  -- Split `(range (4 N)).filter Nat.Prime` at `S = Nat.sqrt N`
  let S : ℕ := Nat.sqrt N
  have hsplit := Finset.card_filter_add_card_filter_not
    ((Finset.range (4 * N)).filter Nat.Prime) (fun p => p ≤ S)
  have hsmall :
      ((((Finset.range (4 * N)).filter Nat.Prime).filter (fun p => p ≤ S)).card : ℝ) ≤
        (N : ℝ) / Real.log (N : ℝ) := by
    have hsub : (((Finset.range (4 * N)).filter Nat.Prime).filter (fun p => p ≤ S)) ⊆
        Finset.Icc 1 S := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp1, hpS⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp1).2.pos, hpS⟩
    have hcard_S : ((((Finset.range (4 * N)).filter Nat.Prime).filter (fun p => p ≤ S)).card : ℝ) ≤
        (S : ℝ) := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    have hS_le : (S : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : S * S ≤ N := Nat.sqrt_le N
      have hsqR : (S : ℝ) ^ 2 ≤ (N : ℝ) := by
        have hc : ((S * S : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
        simpa [sq] using hc
      nlinarith [Real.sq_sqrt hNR_pos.le, sq_nonneg ((S : ℝ) - Real.sqrt (N : ℝ)),
        Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg S]
    have hhalf_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hNR_pos.le (1 / 2 : ℝ))
      have hr : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNR_pos]; norm_num; exact Real.rpow_one _
      linarith
    exact (hcard_S.trans hS_le).trans hhalf_le
  have hlarge :
      ((((Finset.range (4 * N)).filter Nat.Prime).filter (fun p => ¬ p ≤ S)).card : ℝ) ≤
        16 * (N : ℝ) / Real.log (N : ℝ) := by
    let Lset := ((Finset.range (4 * N)).filter Nat.Prime).filter (fun p => ¬ p ≤ S)
    change (Lset.card : ℝ) ≤ 16 * (N : ℝ) / Real.log (N : ℝ)
    have hp_sq : ∀ p ∈ Lset, (N : ℝ) ≤ (p : ℝ) ^ (2 : ℕ) := by
      intro p hp
      have hgt : S + 1 ≤ p := by
        have hnot := (Finset.mem_filter.mp hp).2
        omega
      have hlt_N : N < (S + 1) ^ 2 := by
        dsimp only [S]
        rw [sq]
        exact Nat.lt_succ_sqrt N
      have hle_p2 : N ≤ p ^ 2 := by
        have := Nat.pow_le_pow_left hgt 2
        omega
      exact_mod_cast hle_p2
    have hlog_lo :
        ((1 / 2 : ℝ) * Real.log (N : ℝ)) * (Lset.card : ℝ) ≤
          ∑ p ∈ Lset, Real.log (p : ℝ) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
      have hl := Real.log_le_log hNR_pos (hp_sq p hp)
      rw [Real.log_pow] at hl
      norm_num at hl
      linarith
    have hL_sub : Lset ⊆ (Finset.Ioc 0 (4 * N)).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨hp_lt, hpp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpp.pos, (Finset.mem_range.mp hp_lt).le⟩, hpp⟩
    have hsum_le_theta :
        (∑ p ∈ Lset, Real.log (p : ℝ)) ≤ Chebyshev.theta ((4 * N : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)).trans ?_
      rw [sum_Ioc_primeLog_eq_theta_sub 0 (4 * N) (Nat.zero_le _)]
      have hth0 : Chebyshev.theta (0 : ℝ) = 0 := by
        rw [Chebyshev.theta_eq_sum_Icc]
        simp [Nat.not_prime_zero]
      linarith
    have hXθ_4N : Xθ ≤ ((4 * N : ℕ) : ℝ) := by
      have h1 : Xθ ≤ max 1 Xθ := le_max_right 1 Xθ
      have h2 : max 1 Xθ ≤ (Nat.ceil (max 1 Xθ) : ℝ) := Nat.le_ceil _
      have h3 : Nat.ceil (max 1 Xθ) + 1 ≤ N := (le_max_right 16 _).trans hN0
      have h3R : ((Nat.ceil (max 1 Xθ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
      push_cast at h3R ⊢
      linarith
    have hth4N : Chebyshev.theta ((4 * N : ℕ) : ℝ) ≤ 8 * (N : ℝ) := by
      have h := hXθ ((4 * N : ℕ) : ℝ) hXθ_4N
      push_cast at h
      linarith
    rw [le_div_iff₀ hlogN_pos]
    nlinarith [hlog_lo, hsum_le_theta, hth4N]
  have hsplitR :
      (((Finset.range (4 * N)).filter Nat.Prime).card : ℝ) =
        ((((Finset.range (4 * N)).filter Nat.Prime).filter (fun p => p ≤ S)).card : ℝ) +
          ((((Finset.range (4 * N)).filter Nat.Prime).filter (fun p => ¬ p ≤ S)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hsplitR]
  linarith

/-- **Aggregate `O(N^2 / (log N)^3)` Narrow-Shell Semiprime Defect Bound:**
eventually for all `N : ℕ` and every `z : ℕ`, summing the narrow-shell semiprime defect across
`M ∈ dyadicEvenTargetBlock N` yields at most `1377 N^2 / (log N)^3`. -/
theorem eventually_sum_dyadicBlock_narrowShellDefect_le :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℕ,
      (∑ M ∈ dyadicEvenTargetBlock N,
          ((((dyadicPrimeComplementWindow M N).filter
            (fun p => IsNarrowShellSemiprime N z (M - p))).card : ℕ) : ℝ)) ≤
        1377 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 3 := by
  filter_upwards [eventually_card_narrowShellSemiprimes_Ioc_le,
    eventually_card_primes_lt_four_mul_le,
    eventually_ge_atTop 4] with N hsemi hprimes hN4 z
  let P4 : Finset ℕ := (Finset.range (4 * N)).filter Nat.Prime
  let Ssemi : Finset ℕ := (Finset.Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)
  -- Inject `Sigma` of `(M, p)` into `P4 ×ˢ Ssemi` via `⟨M, p⟩ ↦ (p, M - p)`
  have hcard_sigma :
      (∑ M ∈ dyadicEvenTargetBlock N,
          ((dyadicPrimeComplementWindow M N).filter
            (fun p => IsNarrowShellSemiprime N z (M - p))).card) ≤
        (P4 ×ˢ Ssemi).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun mp : Σ _M : ℕ, ℕ => (mp.2, mp.1 - mp.2)) ?_ ?_
    · intro mp hmp
      rcases Finset.mem_sigma.mp hmp with ⟨hM, hp⟩
      rcases Finset.mem_filter.mp hM with ⟨_, _, _, h2M7⟩
      rcases Finset.mem_filter.mp hp with ⟨hpW, hsemi_mp⟩
      rcases Finset.mem_filter.mp hpW with ⟨hp_lt_M, hpp, hlo, hhi⟩
      have hp_lt_4N : mp.2 < 4 * N := by
        have := Finset.mem_range.mp hp_lt_M
        omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt_4N, hpp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hsemi_mp⟩⟩
    · intro mp₁ hmp₁ mp₂ hmp₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases Finset.mem_sigma.mp hmp₁ with ⟨_, hp₁⟩
      rcases Finset.mem_sigma.mp hmp₂ with ⟨_, hp₂⟩
      have hlt₁ : mp₁.2 < mp₁.1 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
      have hlt₂ : mp₂.2 < mp₂.1 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
      have hM_eq : mp₁.1 = mp₂.1 := by omega
      cases mp₁; cases mp₂
      dsimp only at heq hM_eq
      subst hM_eq
      subst heq.1
      rfl
  rw [Finset.card_product] at hcard_sigma
  have hcast_sigma :
      (∑ M ∈ dyadicEvenTargetBlock N,
          ((((dyadicPrimeComplementWindow M N).filter
            (fun p => IsNarrowShellSemiprime N z (M - p))).card : ℕ) : ℝ)) ≤
        (P4.card : ℝ) * (Ssemi.card : ℝ) := by
    exact_mod_cast hcard_sigma
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    (∑ M ∈ dyadicEvenTargetBlock N,
        ((((dyadicPrimeComplementWindow M N).filter
          (fun p => IsNarrowShellSemiprime N z (M - p))).card : ℕ) : ℝ))
      ≤ (P4.card : ℝ) * (Ssemi.card : ℝ) := hcast_sigma
    _ ≤ (17 * (N : ℝ) / Real.log (N : ℝ)) * (81 * (N : ℝ) / Real.log (N : ℝ) ^ 2) :=
        mul_le_mul hprimes (hsemi z) (Nat.cast_nonneg _) (by positivity)
    _ = 1377 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 3 := by
        field_simp [hlogN_pos.ne']
        ring

private lemma dyadicGoldbachWeight_le_log_sq_mul_windowPrimePairs
    {N M : ℕ} (hN : 1 ≤ N) :
    dyadicGoldbachWeight N M ≤
      Real.log (2 * (N : ℝ)) ^ 2 *
        ((((dyadicPrimeComplementWindow M N).filter (fun p => (M - p).Prime)).card : ℕ) : ℝ) := by
  unfold dyadicGoldbachWeight
  let P := (Finset.Ioc N (2 * N)).filter Nat.Prime
  let Wp := (dyadicPrimeComplementWindow M N).filter (fun p => (M - p).Prime)
  have hsub : P.filter (fun p₁ => (P.filter (fun p₂ => p₁ + p₂ = M)).Nonempty) ⊆ Wp := by
    intro p₁ hp₁
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, p₂, hp₂⟩
    rcases Finset.mem_filter.mp hp₁P with ⟨hp₁Ioc, hp₁_prime⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hsum⟩
    rcases Finset.mem_filter.mp hp₂P with ⟨hp₂Ioc, hp₂_prime⟩
    rcases Finset.mem_Ioc.mp hp₂Ioc with ⟨hp₂_lo, hp₂_hi⟩
    have hp₂_eq : M - p₁ = p₂ := by omega
    have hp₁_lt_M : p₁ < M := by omega
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp₁_lt_M, hp₁_prime, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · rwa [hp₂_eq]
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hinner_le : ∀ p₁ ∈ P,
      (∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ = M), Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) ≤
        if p₁ ∈ Wp then Real.log (2 * (N : ℝ)) ^ 2 else 0 := by
    intro p₁ hp₁
    by_cases hne : (P.filter (fun p₂ => p₁ + p₂ = M)).Nonempty
    · have hp₁Wp : p₁ ∈ Wp := hsub (Finset.mem_filter.mpr ⟨hp₁, hne⟩)
      rw [if_pos hp₁Wp]
      rcases hne with ⟨p₂₀, hp₂₀⟩
      have hsing : P.filter (fun p₂ => p₁ + p₂ = M) = {p₂₀} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hp₂₀, fun p₂ hp₂ => ?_⟩
        have h1 := (Finset.mem_filter.mp hp₂₀).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        omega
      rw [hsing, Finset.sum_singleton, sq]
      have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₁).2.pos
      have hp₁_le : (p₁ : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2
      have hp₁_1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₁).2.one_lt.le
      have hp₂₀P := (Finset.mem_filter.mp hp₂₀).1
      have hp₂_pos : (0 : ℝ) < (p₂₀ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₂₀P).2.pos
      have hp₂_le : (p₂₀ : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂₀P).1).2
      exact mul_le_mul (Real.log_le_log hp₁_pos hp₁_le) (Real.log_le_log hp₂_pos hp₂_le)
        (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp₂₀P).2.one_lt.le))
        (Real.log_nonneg h2N1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      split_ifs <;> positivity
  calc
    ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ = M), Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)
      ≤ ∑ p₁ ∈ P, (if p₁ ∈ Wp then Real.log (2 * (N : ℝ)) ^ 2 else 0) :=
        Finset.sum_le_sum hinner_le
    _ = ((P.filter (fun p₁ => p₁ ∈ Wp)).card : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Wp.card : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hsub2 : P.filter (fun p₁ => p₁ ∈ Wp) ⊆ Wp := fun _ h => (Finset.mem_filter.mp h).2
        exact_mod_cast Finset.card_le_card hsub2
    _ = Real.log (2 * (N : ℝ)) ^ 2 * (Wp.card : ℝ) := mul_comm _ _

/-- **Unconditional Almost-All Dyadic Positivity of the Cubic-Rough Buchstab Minorant:**
eventually for all `N : ℕ` and *every* `z : ℕ` satisfying `z ≤ ⌊√(2 N)⌋ + 1` and `2 N < z^3`, all
even targets `M ∈ dyadicEvenTargetBlock N` outside at most `265000 N / log N` exceptions satisfy
`∑_{p ∈ dyadicPrimeComplementWindow M N} cubicRoughBuchstabWeight N z (M - p) ≥ N / (48 (log(2 N))^2) > 0`. -/
theorem eventually_almost_all_dyadic_cubicRoughBuchstab_pos :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℕ,
      z ≤ Nat.sqrt (2 * N) + 1 → 2 * N < z ^ 3 →
        ((((dyadicEvenTargetBlock N).filter (fun M : ℕ =>
            ¬ ((N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2) ≤
              ∑ p ∈ dyadicPrimeComplementWindow M N,
                cubicRoughBuchstabWeight N z (M - p)))).card : ℕ) : ℝ) ≤
          265000 * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨N_sup, hsup⟩ := exists_norm_dyadicPrimeGridSum_minor_le
    exists_norm_sum_primeLog_majorArc_sub_le
  obtain ⟨N_maj, hmaj_re⟩ := exists_majorArc_re_ge_div_twelve
    exists_norm_sum_primeLog_majorArc_sub_le
  -- `2304 * N^(2999/3000) * (log(2 N))^2 ≤ N / log N` eventually
  have hev_minor_budget : ∀ᶠ N : ℕ in atTop,
      2304 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 ≤
        (N : ℝ) / Real.log (N : ℝ) := by
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 12000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 12000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      ht.eventually_ge_atTop (2304 * 4),
      eventually_ge_atTop 4] with N hlog hgrow hN4
    have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogN_pos.le,
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog
    have hl2 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul two_ne_zero hNpos.ne']
      have : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hlog3 : Real.log (2 * (N : ℝ)) ^ 2 * Real.log (N : ℝ) ≤
        4 * (N : ℝ) ^ (3 / 12000 : ℝ) := by
      have h1 : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 12000 : ℝ) := by linarith
      calc
        Real.log (2 * (N : ℝ)) ^ 2 * Real.log (N : ℝ)
          ≤ (2 * (N : ℝ) ^ (1 / 12000 : ℝ)) ^ 2 * (N : ℝ) ^ (1 / 12000 : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2) hlog
              hlogN_pos.le (by positivity)
        _ = 4 * (((N : ℝ) ^ (1 / 12000 : ℝ)) ^ (2 : ℕ) * (N : ℝ) ^ (1 / 12000 : ℝ)) := by ring
        _ = 4 * (N : ℝ) ^ (3 / 12000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
            norm_num
    rw [le_div_iff₀ hlogN_pos]
    calc
      2304 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 * Real.log (N : ℝ)
        = 2304 * (N : ℝ) ^ (2999 / 3000 : ℝ) *
            (Real.log (2 * (N : ℝ)) ^ 2 * Real.log (N : ℝ)) := by ring
      _ ≤ 2304 * (N : ℝ) ^ (2999 / 3000 : ℝ) * (4 * (N : ℝ) ^ (3 / 12000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = (2304 * 4) * ((N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ (3 / 12000 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 12000 : ℝ) *
            ((N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ (3 / 12000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hgrow (by positivity)
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          norm_num
          exact Real.rpow_one _
  filter_upwards [eventually_sum_dyadicBlock_narrowShellDefect_le,
    hev_minor_budget,
    eventually_ge_atTop (max (max N_sup N_maj) 16)] with N hsemi_agg hmin_b hN0 z hz_hi hz_cube
  have hNsup : N_sup ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN0
  have hNmaj : N_maj ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN0
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN0
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) :=
    Real.log_pos (by linarith)
  -- Exceptional set 1: `dyadicGoldbachWeight N M < N / 24`
  let E_gw : Finset ℕ := (dyadicEvenTargetBlock N).filter
    (fun M => dyadicGoldbachWeight N M < (N : ℝ) / 24)
  have hE_gw_le : (E_gw.card : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    have hE_sub : E_gw ⊆ Finset.range (5 * N) := by
      intro M hM
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).1
    have hlarge : ∀ M ∈ E_gw,
        (N : ℝ) / 24 ≤
          ‖(1 / ((5 * N : ℕ) : ℂ)) *
            ∑ r ∈ (Finset.range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
              dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))‖ := by
      intro M hM
      rcases Finset.mem_filter.mp hM with ⟨hMblock, hgw_lt⟩
      rcases Finset.mem_filter.mp hMblock with ⟨hMR_mem, hMeven, hM1, hM2⟩
      have hfour := dyadicGoldbach_eq_grid_fourier (by omega : 4 * N < 5 * N)
        (Finset.mem_range.mp hMR_mem)
      have hpart_grid :
          ∑ r ∈ Finset.range (5 * N),
              dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) =
            ∑ r ∈ majorArcGrid N,
                dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) +
              ∑ r ∈ (Finset.range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
                dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) := by
        have hfl := (Finset.sum_filter_add_sum_filter_not (Finset.range (5 * N))
          (fun r : ℕ => r ∈ majorArcGrid N)
          (fun r => dyadicPrimeGridSum (5 * N) N r ^ 2 *
            ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))))).symm
        have hmaj_eq : (Finset.range (5 * N)).filter (fun r : ℕ => r ∈ majorArcGrid N) =
            majorArcGrid N := by
          ext r
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun hr => majorArcGrid_subset N hr
        rwa [hmaj_eq] at hfl
      rw [hpart_grid, mul_add] at hfour
      have hm_re := hmaj_re N hNmaj M hMeven hM1 hM2
      have hre_eq := congrArg Complex.re hfour
      simp only [Complex.ofReal_re, Complex.add_re] at hre_eq
      have hneg_re :
          (N : ℝ) / 24 ≤
            (-((1 / ((5 * N : ℕ) : ℂ)) *
              ∑ r ∈ (Finset.range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
                dyadicPrimeGridSum (5 * N) N r ^ 2 *
                  ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))))).re := by
        rw [Complex.neg_re]
        linarith only [hm_re, hre_eq, hgw_lt]
      exact hneg_re.trans ((Complex.re_le_norm _).trans_eq (norm_neg _))
    have hfourth := card_dyadicPrimeGrid_minorArc_large_le (by omega : 2 * N < 5 * N)
      (fun r : ℕ => r ∉ majorArcGrid N)
      (B := 2 * (N : ℝ) ^ (5999 / 6000 : ℝ))
      (Δ := (N : ℝ) / 24)
      (by positivity) (by positivity)
      (hsup N hNsup) hE_sub hlarge
    have hlog_sq_sum :
        ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2 ≤
          (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
      calc
        ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2
          ≤ ∑ _p ∈ Finset.Ioc N (2 * N), Real.log (2 * (N : ℝ)) ^ 2 := by
            refine (Finset.sum_le_sum fun p hp => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => sq_nonneg _)
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
            have hp_1 : (1 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
            have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by
              exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
            exact pow_le_pow_left₀ (Real.log_nonneg hp_1) (Real.log_le_log hp_pos hp_le) 2
        _ = (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * N - N = N by omega]
    have hrhs_le :
        (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) ^ 2 *
            ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2 ≤
          ((N : ℝ) / Real.log (N : ℝ)) * ((N : ℝ) / 24) ^ 2 := by
      have hpow : ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) * (N : ℝ) =
          (N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (5999 / 6000 : ℝ)) 2,
          ← Real.rpow_mul hNpos.le,
          show (N : ℝ) ^ (5999 / 6000 * (2 : ℕ) : ℝ) * (N : ℝ) =
            (N : ℝ) ^ (5999 / 6000 * (2 : ℕ) : ℝ) * (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hNpos,
          ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
        norm_num
      calc
        (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) ^ 2 *
            ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2
          ≤ (4 * ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ)) *
              ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) := by
            rw [show (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) ^ 2 =
                4 * ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) by ring]
            exact mul_le_mul_of_nonneg_left hlog_sq_sum (by positivity)
        _ = (2304 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) *
              ((N : ℝ) / 24) ^ 2 := by
            calc
              (4 * ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ)) *
                  ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2)
                = 4 * (((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) * (N : ℝ)) *
                    Real.log (2 * (N : ℝ)) ^ 2 := by ring
              _ = 4 * ((N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ 2) *
                    Real.log (2 * (N : ℝ)) ^ 2 := by rw [hpow]
              _ = (2304 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) *
                    ((N : ℝ) / 24) ^ 2 := by ring
        _ ≤ ((N : ℝ) / Real.log (N : ℝ)) * ((N : ℝ) / 24) ^ 2 :=
            mul_le_mul_of_nonneg_right hmin_b (sq_nonneg _)
    exact le_of_mul_le_mul_right (hfourth.trans hrhs_le) (by positivity : (0 : ℝ) < ((N : ℝ) / 24) ^ 2)
  -- Exceptional set 2: Markov bound on `D_semi(M, N) > N / (48 (log(2 N))^2)`
  let Dsemi : ℕ → ℝ := fun M =>
    ((((dyadicPrimeComplementWindow M N).filter
      (fun p => IsNarrowShellSemiprime N z (M - p))).card : ℕ) : ℝ)
  let E_semi : Finset ℕ := (dyadicEvenTargetBlock N).filter
    (fun M => (N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2) < Dsemi M)
  have hE_semi_le : (E_semi.card : ℝ) ≤ 264384 * (N : ℝ) / Real.log (N : ℝ) := by
    have hmarkov :
        (E_semi.card : ℝ) * ((N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2)) ≤
          ∑ M ∈ dyadicEvenTargetBlock N, Dsemi M := by
      calc
        (E_semi.card : ℝ) * ((N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2))
          = ∑ _M ∈ E_semi, ((N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ M ∈ E_semi, Dsemi M :=
            Finset.sum_le_sum fun M hM => (Finset.mem_filter.mp hM).2.le
        _ ≤ ∑ M ∈ dyadicEvenTargetBlock N, Dsemi M :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Nat.cast_nonneg _
    have hagg := hmarkov.trans (hsemi_agg z)
    have hl2 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul two_ne_zero hNpos.ne']
      have : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast (show 2 ≤ N by omega))
      linarith
    have hl2_sq : Real.log (2 * (N : ℝ)) ^ 2 ≤ 4 * Real.log (N : ℝ) ^ 2 := by
      calc
        Real.log (2 * (N : ℝ)) ^ 2 ≤ (2 * Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog2N_pos.le hl2 2
        _ = 4 * Real.log (N : ℝ) ^ 2 := by ring
    have hthresh_pos : 0 < (N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2) := by positivity
    have hdiv := (le_div_iff₀ hthresh_pos).mpr hagg
    refine hdiv.trans ?_
    have hrew :
        (1377 * (N : ℝ) ^ 2 / Real.log (N : ℝ) ^ 3) /
            ((N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2)) =
          (66096 * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) / Real.log (N : ℝ) ^ 3 := by
      field_simp [hNpos.ne', hlogN_pos.ne', hlog2N_pos.ne']
      ring
    rw [hrew]
    rw [div_le_div_iff₀ (pow_pos hlogN_pos 3) hlogN_pos]
    have hm : 66096 * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 ≤
        66096 * (N : ℝ) * (4 * Real.log (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hl2_sq (by positivity)
    calc
      66096 * (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 * Real.log (N : ℝ)
        ≤ (66096 * (N : ℝ) * (4 * Real.log (N : ℝ) ^ 2)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right hm hlogN_pos.le
      _ = 264384 * (N : ℝ) * Real.log (N : ℝ) ^ 3 := by ring
  -- Combine: every failing `M` belongs to `E_gw ∪ E_semi`
  let E_fail : Finset ℕ := (dyadicEvenTargetBlock N).filter (fun M : ℕ =>
    ¬ ((N : ℝ) / (48 * Real.log (2 * (N : ℝ)) ^ 2) ≤
      ∑ p ∈ dyadicPrimeComplementWindow M N, cubicRoughBuchstabWeight N z (M - p)))
  have hsub_fail : E_fail ⊆ E_gw ∪ E_semi := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMblock, hnot_buch⟩
    by_cases hgw : dyadicGoldbachWeight N M < (N : ℝ) / 24
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hMblock, hgw⟩)
    · push_neg at hgw
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hMblock, ?_⟩
      by_contra hle_semi
      push_neg at hle_semi
      -- Use `sum_cubicRoughBuchstabWeight_add_narrowShell_eq` with `w = fun _ => 1`
      have hbuch_id := sum_cubicRoughBuchstabWeight_add_narrowShell_eq
        hN1 hz_hi hz_cube (fun _ => (1 : ℝ))
      simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hbuch_id
      have hpp_ge :
          (N : ℝ) / (24 * Real.log (2 * (N : ℝ)) ^ 2) ≤
            ((((dyadicPrimeComplementWindow M N).filter (fun p => (M - p).Prime)).card : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := hgw.trans (dyadicGoldbachWeight_le_log_sq_mul_windowPrimePairs hN1 (M := M))
        have h2 : (N : ℝ) / 24 * (24 * Real.log (2 * (N : ℝ)) ^ 2) =
            (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by ring
        nlinarith
      dsimp only [Dsemi] at hle_semi
      apply hnot_buch
      linarith
  have hcard_fail : (E_fail.card : ℝ) ≤ (E_gw.card : ℝ) + (E_semi.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_fail).trans (Finset.card_union_le _ _)
  calc
    (E_fail.card : ℝ)
      ≤ (N : ℝ) / Real.log (N : ℝ) + 264384 * (N : ℝ) / Real.log (N : ℝ) :=
        hcard_fail.trans (add_le_add hE_gw_le hE_semi_le)
    _ ≤ 265000 * (N : ℝ) / Real.log (N : ℝ) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hlogN_pos.le
        linarith

#print axioms buchstab_linear_sieve_balance_eq
#print axioms buchstab_linear_sieve_balance_neg_of_lt_one
#print axioms buchstab_linear_sieve_balance_eq_zero_at_one
#print axioms sum_composite_measure_cubicRoughBuchstabWeight_eq
#print axioms sum_composite_measure_cubicRoughBuchstabWeight_nonpos
#print axioms card_narrowShellSemiprimes_Ioc_le_sq_shellPrimes
#print axioms eventually_card_narrowShellSemiprimes_Ioc_le
#print axioms eventually_sum_Ioc_cubicRoughBuchstabWeight_pos
#print axioms eventually_sum_dyadicBlock_narrowShellDefect_le
#print axioms eventually_almost_all_dyadic_cubicRoughBuchstab_pos

end
end GaloisForLFunctions.Goldbach.Parity