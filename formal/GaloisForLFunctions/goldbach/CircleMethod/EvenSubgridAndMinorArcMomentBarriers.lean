import GaloisForLFunctions.goldbach.CircleMethod.MinorArcL2Obstruction
import GaloisForLFunctions.goldbach.CircleMethod.TruncatedSingularSeries

/-!
# Even-Subgrid Antipodal Folding, `2`-Adic Singular-Series Pairing, Hausdorff–Young Barrier, and Dual Eighth-Moment Convolution Law

`MinorArcL2Obstruction` proved that unphased `L²` minor-arc bounds fail at every single target
whenever major arcs carry at most half of all Parseval energy, while retaining the additive phase
`e(-M r / R)` yields the dual fourth-moment exceptional-set inequality
`∑_{M ∈ E} ‖(1 / R) ∑_{r ∈ m} S_N(r)² e(-M r / R)‖² ≤ (1 / R) ∑_{r ∈ m} ‖S_N(r)‖⁴`.

This module establishes the `2`-adic parity structure, universal Hausdorff–Young barrier, and
higher-moment convolution law governing phase-retained single-target minor-arc extraction:

1. **Odd-target identical vanishing & omitted-`q = 2` major-arc parity obstruction
   (`dyadicGoldbachWeight_eq_zero_of_odd`, `odd_target_minorArc_re_eq_neg_majorArc_re`,
   `omitted_half_arc_odd_target_minorArc_neg`):**
   For `N ≥ 2` and odd `M`, every prime in `(N, 2 N]` is odd, so `dyadicGoldbachWeight N M = 0`
   identically and `Re M(M) = -Re J(M)` for `4 N < R, M < R`. On the `q = 1` center `P₀ = (· = 0)`
   alone, `Re M(M) = -(1 / R) (∑_{N < p ≤ 2 N} log p)² < 0` on every odd target `M < R`.

2. **Exact `2`-adic pairing cancellation of the truncated singular series on odd targets
   (`truncatedSingularSeries_odd_eq_dyadic_tail`):**
   For every odd `M` and every cutoff `Q`, pairing each odd `d ≤ Q / 2` with `2 d ≤ Q` cancels
   `[1, Q / 2]` identically (`c_{2 d}(M) = -c_d(M)`), collapsing `∑_{1 ≤ q ≤ Q} (μ(q)² / φ(q)²) c_q(M)`
   to the dyadic odd boundary shell `Q / 2 < d ≤ Q` (`¬ 2 ∣ d`).

3. **Antipodal parity inversion, lossless half-grid folding, and exact half-grid Parseval on
   `ℤ / (2 R') ℤ` (`dyadicPrimeGridSum_add_half`, `minorArcFourier_odd_eq_zero_of_half_periodic`,
   `minorArcFourier_even_eq_halfGrid`, `sum_norm_sq_dyadicPrimeGridSum_halfGrid`):**
   For `N ≥ 2` and `R' > 0`, `S_{2 R', N}(r + R') = -S_{2 R', N}(r)` and
   `S_{2 R', N}(r + R')² = S_{2 R', N}(r)²`. Any `R'`-periodic minor-arc predicate `Q` annihilates
   every odd target `2 K + 1` identically, folds every even target `2 K` without loss onto the
   half-grid `ℤ / R' ℤ`, and preserves full Parseval density
   `∑_{r < R'} ‖S_{2 R', N}(r)‖² = R' ∑_{N < p ≤ 2 N} (log p)²` (`N < R'`).

4. **Universal Hausdorff–Young / dual `ℓ^{p'}`-frequency barrier for all `p ≥ 2`
   (`hausdorff_young_minorArc_lower_bound`, `hausdorff_young_halfGrid_minorArc_obstruction`):**
   By finite Jensen convexity of `x ↦ x^{p'}` (`p' = p / (p - 1) > 1`), the Hausdorff–Young
   majorant `(R')^{1 / p - 1} (∑_{r < R', Q r} ‖S(r)‖^{2 p'})^{1 / p'}` is bounded below for
   **every** `p ≥ 2` by the unphased `L²` average `(1 / R') ∑_{r < R', Q r} ‖S(r)‖²`, exceeding
   `(1 / 2) ∑_{N < p ≤ 2 N} (log p)² ≍ N log N` independently of any `L^∞` minor-arc bound.

5. **Exact phase-retained dual eighth-moment cyclic convolution law and `s = 0` conjugation floor
   (`sum_norm_pow_four_halfGrid_fourier_eq`,
   `sum_norm_pow_four_halfGrid_minorArc_ge_zero_shift`):**
   On `ℤ / R' ℤ`, `∑_{K < R'} ‖M(2 K)‖⁴` equals `(R')^{-3}` times the `ℓ²` energy of the cyclic
   pair-convolution of `1_Q · S²`, whose `s = 0` slice evaluates to `(∑_{r < R', Q r} ‖S(r)‖⁴)²`
   via `S(R' - r)² = conj(S(r)²)`, isolating off-zero-slice (`1 ≤ s < R'`) phase cancellation as
   the exact mechanism beyond fourth-moment / Hausdorff–Young bounds.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-! ## Part I: Odd-Target Vanishing and Omitted-`q = 2` Major-Arc Parity Obstruction -/

private lemma ex_half_eq_neg_one : ex (1 / 2 : ℝ) = -1 := by
  have hsum := sum_ex_mul_div (R := 2) (by norm_num) (d := 1) (by norm_num)
  rw [if_neg one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 : ex (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 1 := by
    have : (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 0 := by norm_num
    rw [this, ex_zero]
  have h1 : ex (((1 : ℤ) : ℝ) * (1 : ℕ) / (2 : ℕ)) = ex (1 / 2 : ℝ) := by
    congr 1; norm_num
  rw [h0, h1] at hsum
  linear_combination hsum

private lemma ex_neg_half_eq_neg_one : ex (-(1 / 2 : ℝ)) = -1 := by
  have h := ex_add_int (-(1 / 2 : ℝ)) 1
  have harg : (-(1 / 2 : ℝ)) + ((1 : ℤ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [harg] at h
  rw [← h, ex_half_eq_neg_one]

private lemma odd_of_mem_dyadic_primes {N p : ℕ} (hN : 2 ≤ N)
    (hp : p ∈ (Ioc N (2 * N)).filter Nat.Prime) : ¬ (2 ∣ p) := by
  rcases mem_filter.mp hp with ⟨hpIoc, hprime⟩
  have hp_gt2 : 2 < p := lt_of_le_of_lt hN (mem_Ioc.mp hpIoc).1
  intro h2
  rcases (Nat.dvd_prime hprime).mp h2 with h1 | hEq <;> omega

/-- **Identical vanishing of `dyadicGoldbachWeight` on odd targets (`N ≥ 2`):**
every prime in `(N, 2 N]` is odd, so no two primes in `(N, 2 N]` sum to an odd integer `M`. -/
theorem dyadicGoldbachWeight_eq_zero_of_odd {N M : ℕ} (hN : 2 ≤ N) (hModd : Odd M) :
    dyadicGoldbachWeight N M = 0 := by
  rcases hModd with ⟨k, rfl⟩
  unfold dyadicGoldbachWeight
  refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
  refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
  rcases mem_filter.mp hp₂ with ⟨hp₂P, hsum⟩
  have ho₁ : ¬ (2 ∣ p₁) := odd_of_mem_dyadic_primes hN hp₁
  have ho₂ : ¬ (2 ∣ p₂) := odd_of_mem_dyadic_primes hN hp₂P
  exfalso
  have heven_sum : 2 ∣ (p₁ + p₂) := by
    have hmod₁ : p₁ % 2 = 1 := by
      by_contra hne; exact ho₁ ⟨p₁ / 2, by omega⟩
    have hmod₂ : p₂ % 2 = 1 := by
      by_contra hne; exact ho₂ ⟨p₂ / 2, by omega⟩
    exact ⟨p₁ / 2 + p₂ / 2 + 1, by omega⟩
  rw [hsum] at heven_sum
  rcases heven_sum with ⟨m, hm⟩
  omega

/-- **Exact minor-vs-major sign opposition on odd targets:** whenever `N ≥ 2`, `4 N < R`, and
`M < R` is odd, the real minor-arc contribution equals minus the real major-arc contribution for
every major-arc predicate `P`. -/
theorem odd_target_minorArc_re_eq_neg_majorArc_re {R N M : ℕ}
    (hN : 2 ≤ N) (hRN : 4 * N < R) (hMR : M < R) (hModd : Odd M)
    (P : ℕ → Prop) [DecidablePred P] :
    ((1 / (R : ℂ)) * ∑ r ∈ (range R).filter (fun r : ℕ => ¬ P r),
        dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R))).re =
      -(((1 / (R : ℂ)) * ∑ r ∈ (range R).filter P,
          dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R))).re) := by
  have hfour := dyadicGoldbach_eq_grid_fourier hRN hMR
  rw [dyadicGoldbachWeight_eq_zero_of_odd hN hModd, Complex.ofReal_zero,
    ← Finset.sum_filter_add_sum_filter_not (range R) P, mul_add] at hfour
  have hre := congrArg Complex.re hfour
  simp only [Complex.zero_re, Complex.add_re] at hre
  linarith only [hre]

/-- **Omitted-`q = 2` major-arc parity obstruction:** if the major-arc set consists only of the
zero frequency `r = 0` (`P₀ = (· = 0)`), every odd target `M < R` (`N ≥ 2, 4 N < R`) forces the
real minor-arc Fourier transform to equal `-(1 / R) (∑_{N < p ≤ 2 N} log p)²`. -/
theorem omitted_half_arc_odd_target_minorArc_neg {R N M : ℕ}
    (hN : 2 ≤ N) (hRN : 4 * N < R) (hMR : M < R) (hModd : Odd M) :
    ((1 / (R : ℂ)) * ∑ r ∈ (range R).filter (fun r : ℕ => r ≠ 0),
        dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R))).re =
      -((1 / (R : ℝ)) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2) := by
  have hopp := odd_target_minorArc_re_eq_neg_majorArc_re hN hRN hMR hModd (fun r : ℕ => r = 0)
  have hR_pos : 0 < R := by omega
  have hfilt : (range R).filter (fun r : ℕ => r = 0) = {0} := by
    ext r
    simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hR_pos, h⟩⟩
  have hS0 : dyadicPrimeGridSum R N 0 =
      (((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) : ℝ) : ℂ) := by
    unfold dyadicPrimeGridSum
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [ex_zero]
  have hex0 : ex (-((M : ℝ) * (0 : ℕ) / (R : ℕ))) = 1 := by
    have h0 : -((M : ℝ) * (0 : ℕ) / (R : ℕ)) = 0 := by simp
    rw [h0, ex_zero]
  have hmaj :
      ((1 / (R : ℂ)) * ∑ r ∈ (range R).filter (fun r : ℕ => r = 0),
          dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R))).re =
        (1 / (R : ℝ)) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 := by
    rw [hfilt, Finset.sum_singleton, hS0, hex0, mul_one]
    have hreal :
        (1 / (R : ℂ)) *
            ((((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) : ℝ) : ℂ) ^ 2) =
          ((((1 / (R : ℝ)) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 : ℝ)) : ℂ) := by
      push_cast
      rfl
    rw [hreal, Complex.ofReal_re]
  simpa only [hmaj] using hopp

/-! ## Part II: Exact `2`-Adic Pairing Cancellation of the Truncated Singular Series on Odd Targets -/

private lemma ramanujanInt_two_mul_odd_of_odd {d M : ℕ}
    (hd_odd : ¬ (2 ∣ d)) (hM_odd : Odd M) :
    ramanujanInt (2 * d) M = -ramanujanInt d M := by
  have hnot2M : ¬ (2 ∣ M) := by
    rcases hM_odd with ⟨k, rfl⟩
    rintro ⟨m, hm⟩; omega
  have hcop2M : Nat.Coprime 2 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2M
  have hgcd : Nat.gcd M (2 * d) = Nat.gcd M d := by
    refine Nat.dvd_antisymm ?_
      (Nat.dvd_gcd (Nat.gcd_dvd_left M d)
        ((Nat.gcd_dvd_right M d).trans (dvd_mul_left d 2)))
    refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hcop_g : Nat.Coprime (Nat.gcd M (2 * d)) 2 :=
      hcop2M.symm.coprime_dvd_left (Nat.gcd_dvd_left _ _)
    exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_right M (2 * d))
  unfold ramanujanInt
  rw [hgcd, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e ∣ d := (Nat.dvd_of_mem_divisors he).trans (Nat.gcd_dvd_right M d)
  have hdiv_eq : (2 * d) / e = 2 * (d / e) := Nat.mul_div_assoc 2 hed
  have hnot2_de : ¬ (2 ∣ (d / e)) := fun h =>
    hd_odd (h.trans ⟨e, (Nat.div_mul_cancel hed).symm⟩)
  have hcop2_de : Nat.Coprime 2 (d / e) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2_de
  rw [hdiv_eq,
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hcop2_de,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

/-- **Exact `2`-adic pairing cancellation of the truncated singular series on odd targets:**
for every odd integer `M` and every cutoff `Q`, pairing each odd `d ≤ Q / 2` with `2 d ≤ Q`
cancels `[1, Q / 2]` identically, leaving only the dyadic odd boundary shell `Q / 2 < d ≤ Q`. -/
theorem truncatedSingularSeries_odd_eq_dyadic_tail {M : ℕ} (hModd : Odd M) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q,
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ramanujanSum q M =
      ∑ d ∈ (Ioc (Q / 2) Q).filter (fun d : ℕ => ¬ (2 ∣ d)),
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) ^ 2 / (d.totient : ℂ) ^ 2) *
          ramanujanSum d M := by
  let term (q : ℕ) : ℂ :=
    (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q M
  change ∑ q ∈ Icc 1 Q, term q = ∑ d ∈ (Ioc (Q / 2) Q).filter (fun d : ℕ => ¬ (2 ∣ d)), term d
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 Q) (fun q : ℕ => 2 ∣ q)]
  -- Map `Icc 1 (Q / 2)` onto `(Icc 1 Q).filter (2 ∣ ·)` via `d ↦ 2 * d`.
  have heven_map :
      (Icc 1 Q).filter (fun q : ℕ => 2 ∣ q) =
        (Icc 1 (Q / 2)).map ⟨(2 * ·), mul_right_injective₀ (by omega : (2 : ℕ) ≠ 0)⟩ := by
    ext q
    simp only [mem_filter, mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hq1, hqQ⟩, ⟨d, rfl⟩⟩
      exact ⟨d, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨d, ⟨hd1, hdQ⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨d, rfl⟩⟩
  have hterm_two_mul : ∀ d ∈ Icc 1 (Q / 2),
      term (2 * d) = if 2 ∣ d then 0 else -term d := by
    intro d hd
    have hd_pos : 0 < d := (mem_Icc.mp hd).1
    by_cases h2d : 2 ∣ d
    · rw [if_pos h2d]
      rcases h2d with ⟨k, rfl⟩
      have hnsq : ¬ Squarefree (2 * (2 * k)) := by
        intro hsq
        have hu : IsUnit (2 : ℕ) := hsq 2 ⟨k, by ring⟩
        have h21 : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hu
        omega
      have hμ0 : ArithmeticFunction.moebius (2 * (2 * k)) = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
      dsimp only [term]
      simp [hμ0]
    · rw [if_neg h2d]
      have hcop2d : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2d
      have hμ2d : (ArithmeticFunction.moebius (2 * d) : ℤ) ^ 2 =
          (ArithmeticFunction.moebius d : ℤ) ^ 2 := by
        rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
          ArithmeticFunction.isMultiplicative_moebius hcop2d,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        ring
      have hφ2d : (2 * d).totient = d.totient := by
        rw [Nat.totient_mul hcop2d, Nat.totient_prime Nat.prime_two]
        omega
      have hc2d : ramanujanSum (2 * d) M = -ramanujanSum d M := by
        rw [ramanujanSum_eq_ramanujanInt (by omega : 0 < 2 * d) M,
          ramanujanSum_eq_ramanujanInt hd_pos M,
          ramanujanInt_two_mul_odd_of_odd h2d hModd, Int.cast_neg]
      dsimp only [term]
      have hμC : (((ArithmeticFunction.moebius (2 * d) : ℤ) : ℂ) ^ 2) =
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) ^ 2) := by
        exact_mod_cast hμ2d
      rw [hμC, hφ2d, hc2d]
      ring
  rw [heven_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl hterm_two_mul]
  have hfilt_neg :
      (∑ d ∈ Icc 1 (Q / 2), if 2 ∣ d then (0 : ℂ) else -term d) =
        -(∑ d ∈ (Icc 1 (Q / 2)).filter (fun d : ℕ => ¬ (2 ∣ d)), term d) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h2 : 2 ∣ d
    · simp [h2]
    · simp [h2]
  rw [hfilt_neg]
  -- Split `(Icc 1 Q).filter (¬ 2 ∣ ·)` into `d ≤ Q / 2` and `Q / 2 < d`.
  have hodd_split :
      (∑ d ∈ (Icc 1 Q).filter (fun d : ℕ => ¬ (2 ∣ d)), term d) =
        (∑ d ∈ (Icc 1 (Q / 2)).filter (fun d : ℕ => ¬ (2 ∣ d)), term d) +
          (∑ d ∈ (Ioc (Q / 2) Q).filter (fun d : ℕ => ¬ (2 ∣ d)), term d) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Icc 1 Q).filter (fun d : ℕ => ¬ (2 ∣ d))) (fun d : ℕ => d ≤ Q / 2)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [mem_filter, mem_Icc]
      have hle : Q / 2 ≤ Q := Nat.div_le_self Q 2
      exact ⟨fun ⟨⟨⟨h1, _⟩, ho⟩, h2⟩ => ⟨⟨h1, h2⟩, ho⟩,
        fun ⟨⟨h1, h2⟩, ho⟩ => ⟨⟨⟨h1, h2.trans hle⟩, ho⟩, h2⟩⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [mem_filter, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨⟨⟨_, hQ⟩, ho⟩, hgt⟩ => ⟨⟨by omega, hQ⟩, ho⟩,
        fun ⟨⟨hgt, hQ⟩, ho⟩ => ⟨⟨⟨by omega, hQ⟩, ho⟩, by omega⟩⟩
  rw [hodd_split]
  ring

/-! ## Part III: Antipodal Parity Inversion and Half-Grid Folding on `ℤ / (2 R') ℤ` -/

/-- **Antipodal parity inversion:** for `N ≥ 2` and `R' > 0`, shifting the grid frequency by half
a period `R'` on `ℤ / (2 R') ℤ` negates `dyadicPrimeGridSum (2 * R') N` identically. -/
theorem dyadicPrimeGridSum_add_half {R' N : ℕ} (hR' : 0 < R') (hN : 2 ≤ N) (r : ℕ) :
    dyadicPrimeGridSum (2 * R') N (r + R') = -dyadicPrimeGridSum (2 * R') N r := by
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'.ne'
  unfold dyadicPrimeGridSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hodd : ¬ (2 ∣ p) := odd_of_mem_dyadic_primes hN hp
  have hm_eq : p = 2 * (p / 2) + 1 := by
    have hmod : p % 2 = 1 := by
      by_contra hne; exact hodd ⟨p / 2, by omega⟩
    omega
  have hex_shift :
      ex ((p : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ)) =
        -ex ((p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
    have harg :
        (p : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ) =
          ((p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) + (1 / 2 : ℝ)) + (((p / 2 : ℕ) : ℤ) : ℝ) := by
      conv_lhs => rw [show (p : ℝ) * ((r + R' : ℕ) : ℝ) =
        (p : ℝ) * (r : ℝ) + (p : ℝ) * (R' : ℝ) by push_cast; ring]
      rw [add_div]
      have hhalf : (p : ℝ) * (R' : ℝ) / ((2 * R' : ℕ) : ℝ) = (p : ℝ) / 2 := by
        push_cast
        field_simp [hR'r]
      rw [hhalf]
      have hp_cast : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
        conv_lhs => rw [hm_eq]
        push_cast; ring
      have hz_cast : (((p / 2 : ℕ) : ℤ) : ℝ) = ((p / 2 : ℕ) : ℝ) := by norm_cast
      rw [hp_cast, hz_cast]
      have h2R_cast : ((2 * R' : ℕ) : ℝ) = 2 * (R' : ℝ) := by push_cast; ring
      rw [h2R_cast]
      field_simp [hR'r]
      ring
    rw [harg, ex_add_int, ex_add, ex_half_eq_neg_one, mul_neg_one]
  rw [hex_shift]
  ring

/-- Squaring `dyadicPrimeGridSum (2 * R') N` makes it `R'`-periodic on `ℤ / (2 R') ℤ`. -/
theorem dyadicPrimeGridSum_sq_add_half {R' N : ℕ} (hR' : 0 < R') (hN : 2 ≤ N) (r : ℕ) :
    dyadicPrimeGridSum (2 * R') N (r + R') ^ 2 = dyadicPrimeGridSum (2 * R') N r ^ 2 := by
  rw [dyadicPrimeGridSum_add_half hR' hN r, neg_sq]

/-- **Half-periodic odd-target annihilation:** on `R = 2 R'`, any `R'`-periodic minor-arc predicate
`Q` gives zero Fourier coefficient at every odd target `2 K + 1`. -/
theorem minorArcFourier_odd_eq_zero_of_half_periodic {R' N : ℕ}
    (hR' : 0 < R') (hN : 2 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ r < R', Q (r + R') ↔ Q r) (K : ℕ) :
    (1 / ((2 * R' : ℕ) : ℂ)) *
        ∑ r ∈ (range (2 * R')).filter Q,
          dyadicPrimeGridSum (2 * R') N r ^ 2 *
            ex (-(((2 * K + 1 : ℕ) : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) = 0 := by
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'.ne'
  -- Split `range (2 * R')` into `range R'` and `(range R').map (+ R')`.
  have hsplit : (range (2 * R')).filter Q =
      (range R').filter Q ∪
        ((range R').filter Q).map ⟨(· + R'), add_left_injective R'⟩ := by
    ext x
    simp only [mem_union, mem_filter, mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hQx⟩
      by_cases hlt : x < R'
      · exact Or.inl ⟨hlt, hQx⟩
      · refine Or.inr ⟨x - R', ⟨by omega, ?_⟩, by omega⟩
        have heq : (x - R') + R' = x := by omega
        rw [← hQ (x - R') (by omega), heq]
        exact hQx
    · rintro (⟨hlt, hQx⟩ | ⟨r, ⟨hr, hQr⟩, rfl⟩)
      · exact ⟨by omega, hQx⟩
      · exact ⟨by omega, (hQ r hr).mpr hQr⟩
  have hdisj : Disjoint ((range R').filter Q)
      (((range R').filter Q).map ⟨(· + R'), add_left_injective R'⟩) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx2
    rcases hx2 with ⟨r, _, rfl⟩
    have hlt := mem_range.mp (mem_filter.mp hx1).1
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hcancel : ∀ r ∈ (range R').filter Q,
      dyadicPrimeGridSum (2 * R') N (r + R') ^ 2 *
          ex (-(((2 * K + 1 : ℕ) : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ))) =
        -(dyadicPrimeGridSum (2 * R') N r ^ 2 *
            ex (-(((2 * K + 1 : ℕ) : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)))) := by
    intro r _
    rw [dyadicPrimeGridSum_sq_add_half hR' hN r]
    have hex_neg :
        ex (-(((2 * K + 1 : ℕ) : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ))) =
          -ex (-(((2 * K + 1 : ℕ) : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) := by
      have harg :
          -(((2 * K + 1 : ℕ) : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ)) =
            (-(((2 * K + 1 : ℕ) : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) + (-(1 / 2 : ℝ))) +
              ((-(K : ℤ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hR'r]
        ring
      rw [harg, ex_add_int, ex_add, ex_neg_half_eq_neg_one, mul_neg_one]
    rw [hex_neg, mul_neg]
  rw [Finset.sum_congr rfl hcancel, Finset.sum_neg_distrib, add_neg_cancel, mul_zero]

/-- **Lossless even-target half-grid folding:** on `R = 2 R'`, any `R'`-periodic minor-arc
predicate `Q` folds the minor-arc Fourier transform at every even target `2 K` onto `range R'`. -/
theorem minorArcFourier_even_eq_halfGrid {R' N : ℕ}
    (hR' : 0 < R') (hN : 2 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ r < R', Q (r + R') ↔ Q r) (K : ℕ) :
    (1 / ((2 * R' : ℕ) : ℂ)) *
        ∑ r ∈ (range (2 * R')).filter Q,
          dyadicPrimeGridSum (2 * R') N r ^ 2 *
            ex (-(((2 * K : ℕ) : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) =
      (1 / (R' : ℂ)) *
        ∑ r ∈ (range R').filter Q,
          dyadicPrimeGridSum (2 * R') N r ^ 2 *
            ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'.ne'
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
  have hsplit : (range (2 * R')).filter Q =
      (range R').filter Q ∪
        ((range R').filter Q).map ⟨(· + R'), add_left_injective R'⟩ := by
    ext x
    simp only [mem_union, mem_filter, mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hQx⟩
      by_cases hlt : x < R'
      · exact Or.inl ⟨hlt, hQx⟩
      · refine Or.inr ⟨x - R', ⟨by omega, ?_⟩, by omega⟩
        have heq : (x - R') + R' = x := by omega
        rw [← hQ (x - R') (by omega), heq]
        exact hQx
    · rintro (⟨hlt, hQx⟩ | ⟨r, ⟨hr, hQr⟩, rfl⟩)
      · exact ⟨by omega, hQx⟩
      · exact ⟨by omega, (hQ r hr).mpr hQr⟩
  have hdisj : Disjoint ((range R').filter Q)
      (((range R').filter Q).map ⟨(· + R'), add_left_injective R'⟩) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx2
    rcases hx2 with ⟨r, _, rfl⟩
    have hlt := mem_range.mp (mem_filter.mp hx1).1
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hfirst : ∀ r ∈ (range R').filter Q,
      dyadicPrimeGridSum (2 * R') N r ^ 2 *
          ex (-(((2 * K : ℕ) : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) =
        dyadicPrimeGridSum (2 * R') N r ^ 2 *
          ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    intro r _
    congr 2
    push_cast
    field_simp [hR'r]
  have hsecond : ∀ r ∈ (range R').filter Q,
      dyadicPrimeGridSum (2 * R') N (r + R') ^ 2 *
          ex (-(((2 * K : ℕ) : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ))) =
        dyadicPrimeGridSum (2 * R') N r ^ 2 *
          ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    intro r _
    rw [dyadicPrimeGridSum_sq_add_half hR' hN r]
    congr 1
    have harg :
        -(((2 * K : ℕ) : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ)) =
          (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) + ((-(K : ℤ) : ℤ) : ℝ) := by
      push_cast
      field_simp [hR'r]
      ring
    rw [harg, ex_add_int]
  rw [Finset.sum_congr rfl hfirst, Finset.sum_congr rfl hsecond, ← two_mul]
  push_cast
  field_simp [hR'c]

/-- **Exact half-grid Parseval identity (`N ≥ 2, N < R'`):**
factoring out the unimodular carrier `e(r / (2 R'))` maps odd primes `p = 2 m + 1 ∈ (N, 2 N]`
bijectively onto distinct indices `m = (p - 1) / 2 < N ≤ R'`, giving exact Parseval energy on
`range R'` without aliases. -/
theorem sum_norm_sq_dyadicPrimeGridSum_halfGrid {R' N : ℕ}
    (hN : 2 ≤ N) (hNR' : N < R') :
    ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 =
      (R' : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
  have hR'_pos : 0 < R' := by omega
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'_pos.ne'
  let c (m : ℕ) : ℂ :=
    if N < 2 * m + 1 ∧ 2 * m + 1 ≤ 2 * N ∧ Nat.Prime (2 * m + 1) then
      (Real.log ((2 * m + 1 : ℕ) : ℝ) : ℂ)
    else 0
  have hmap_eq :
      (Ioc N (2 * N)).filter Nat.Prime =
        ((range N).filter (fun m : ℕ =>
          N < 2 * m + 1 ∧ 2 * m + 1 ≤ 2 * N ∧ Nat.Prime (2 * m + 1))).map
          ⟨fun m => 2 * m + 1, fun a b h => by dsimp only at h; omega⟩ := by
    ext p
    simp only [mem_filter, mem_Ioc, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hodd : ¬ (2 ∣ p) := odd_of_mem_dyadic_primes hN (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, hp⟩)
      have hp_eq : 2 * (p / 2) + 1 = p := by
        have hmod : p % 2 = 1 := by by_contra hne; exact hodd ⟨p / 2, by omega⟩
        omega
      refine ⟨p / 2, ⟨by omega, ?_, ?_, ?_⟩, hp_eq⟩
      · omega
      · omega
      · rwa [hp_eq]
    · rintro ⟨m, ⟨_, h1, h2, hp⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, hp⟩
  have hcarrier : ∀ r : ℕ,
      dyadicPrimeGridSum (2 * R') N r =
        ex ((r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
          ∑ m ∈ range N, c m * ex ((m : ℝ) * (r : ℝ) / (R' : ℝ)) := by
    intro r
    unfold dyadicPrimeGridSum
    rw [hmap_eq, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [c]
    split_ifs with hc
    · have hexp :
          (((2 * m + 1 : ℕ) : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) =
            ((r : ℝ) / ((2 * R' : ℕ) : ℝ)) + ((m : ℝ) * (r : ℝ) / (R' : ℝ)) := by
        push_cast
        field_simp [hR'r]
        ring
      rw [hexp, ex_add]
      ring
    · ring
  have hnorm_eq : ∀ r ∈ range R',
      ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 =
        Complex.normSq (∑ m ∈ range N, c m * ex ((m : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    intro r _
    rw [hcarrier r, norm_mul, norm_ex, one_mul, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl hnorm_eq, sum_normSq_eq hR'_pos hNR'.le c]
  congr 1
  rw [hmap_eq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [c]
  split_ifs
  · rw [Complex.normSq_ofReal, sq]
  · exact Complex.normSq_zero

/-! ## Part IV: Universal Hausdorff–Young / Dual `ℓ^{p'}`-Frequency Barrier Across All `p ≥ 2` -/

/-- **Universal finite Hölder / Hausdorff–Young lower bound (`p ≥ 2`):**
for every `R' ≥ 1`, every real `p ≥ 2` with dual exponent `p' = p / (p - 1)`, every `z : ℕ → ℂ`,
and every frequency subset `Q`, the Hausdorff–Young frequency norm
`(R')^{1 / p - 1} (∑_{r < R', Q r} ‖z r‖^{2 p'})^{1 / p'}` is at least the `L²` average
`(1 / R') ∑_{r < R', Q r} ‖z r‖²`. -/
theorem hausdorff_young_minorArc_lower_bound {R' : ℕ} (hR' : 1 ≤ R') {p : ℝ} (hp : 2 ≤ p)
    (z : ℕ → ℂ) (Q : ℕ → Prop) [DecidablePred Q] :
    let p' : ℝ := p / (p - 1)
    (1 / (R' : ℝ)) * ∑ r ∈ (range R').filter Q, ‖z r‖ ^ 2 ≤
      ((R' : ℝ) ^ (1 / p - 1)) *
        (∑ r ∈ (range R').filter Q, (‖z r‖ ^ 2) ^ p') ^ (1 / p') := by
  intro p'
  have hp_pos : 0 < p := by linarith only [hp]
  have hpm1_pos : 0 < p - 1 := by linarith only [hp]
  have hp'_ge1 : 1 ≤ p' := by
    dsimp only [p']
    rw [one_le_div hpm1_pos]
    linarith only [hp]
  have hp'_pos : 0 < p' := zero_lt_one.trans_le hp'_ge1
  have hR'_pos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'
  let SQ := (range R').filter Q
  by_cases hSQ : SQ.Nonempty
  · let m : ℕ := SQ.card
    have hm_pos_nat : 0 < m := Finset.card_pos.mpr hSQ
    have hm_le_R' : m ≤ R' := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
    have hm_le : (m : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hm_le_R'
    -- Apply Jensen's inequality `ConvexOn.map_sum_le` to `x ↦ x ^ p'` on `Ici 0` with equal weights `1 / m`.
    have hjensen := (convexOn_rpow hp'_ge1).map_sum_le
      (t := SQ) (w := fun _ => (1 : ℝ) / (m : ℝ)) (p := fun r => ‖z r‖ ^ 2)
      (fun _ _ => by positivity)
      (by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [m]
        exact mul_one_div_cancel hm_pos.ne')
      (fun _ _ => Set.mem_Ici.mpr (sq_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    -- Raise both sides of `((1 / m) * ∑ ‖z r‖^2) ^ p' ≤ (1 / m) * ∑ (‖z r‖^2) ^ p'` to `1 / p'`.
    have hrpow_j := Real.rpow_le_rpow (by positivity) hjensen (by positivity : 0 ≤ 1 / p')
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp'_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _)] at hrpow_j
    -- Multiply by `m / R'` and simplify `m * (1 / m)^(1 / p') = m^(1 - 1 / p') = m^(1 / p) ≤ (R')^(1 / p)`.
    have hmul_m := mul_le_mul_of_nonneg_left hrpow_j hm_pos.le
    rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hmul_m
    have hexp_m : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) ^ (1 / p') = (m : ℝ) ^ (1 / p) := by
      rw [one_div, Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]
      congr 1
      dsimp only [p']
      field_simp [hp_pos.ne', hpm1_pos.ne']
      ring
    rw [← mul_assoc, hexp_m] at hmul_m
    have hm_rpow_le : (m : ℝ) ^ (1 / p) ≤ (R' : ℝ) ^ (1 / p) :=
      Real.rpow_le_rpow hm_pos.le hm_le (by positivity)
    have hsum_le :
        (∑ r ∈ SQ, ‖z r‖ ^ 2) ≤
          ((R' : ℝ) ^ (1 / p)) * (∑ r ∈ SQ, (‖z r‖ ^ 2) ^ p') ^ (1 / p') :=
      hmul_m.trans (mul_le_mul_of_nonneg_right hm_rpow_le (by positivity))
    have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (R' : ℝ))
    refine hdiv.trans_eq ?_
    have hR_exp : (1 / (R' : ℝ)) * ((R' : ℝ) ^ (1 / p)) = (R' : ℝ) ^ (1 / p - 1) := by
      rw [one_div, ← Real.rpow_neg_one (R' : ℝ), ← Real.rpow_add hR'_pos]
      congr 1
      ring
    rw [← mul_assoc, hR_exp]
  · have hemp : SQ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSQ
    dsimp only [SQ] at hemp
    rw [hemp, Finset.sum_empty, Finset.sum_empty, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg R') _) (Real.rpow_nonneg le_rfl _)

/-- **Even-subgrid Hausdorff–Young single-target barrier:**
whenever `N ≥ 2`, `N < R'`, `p ≥ 2`, and a major-arc subset `filter P ⊆ range R'` satisfies
`2 |filter P| (∑_{N < p₀ ≤ 2 N} log p₀)² ≤ R' ∑_{N < p₀ ≤ 2 N} (log p₀)²`, the Hausdorff–Young
minor-arc majorant on `range R'` is at least `(1 / 2) ∑_{N < p₀ ≤ 2 N} (log p₀)²` at **every**
exponent `p ≥ 2` simultaneously. -/
theorem hausdorff_young_halfGrid_minorArc_obstruction {R' N : ℕ}
    (hN : 2 ≤ N) (hNR' : N < R') {p : ℝ} (hp : 2 ≤ p)
    (P : ℕ → Prop) [DecidablePred P]
    (hmeas : 2 * (((range R').filter P).card : ℝ) *
        (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 ≤
      (R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) :
    let p' : ℝ := p / (p - 1)
    (1 / 2 : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2 ≤
      ((R' : ℝ) ^ (1 / p - 1)) *
        (∑ r ∈ (range R').filter (fun r : ℕ => ¬ P r),
          (‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2) ^ p') ^ (1 / p') := by
  intro p'
  have hR'1 : 1 ≤ R' := by omega
  have hR'_pos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'1
  have hhy := hausdorff_young_minorArc_lower_bound hR'1 hp
    (dyadicPrimeGridSum (2 * R') N) (fun r : ℕ => ¬ P r)
  dsimp only at hhy
  refine le_trans ?_ hhy
  have hpars := sum_norm_sq_dyadicPrimeGridSum_halfGrid hN hNR'
  rw [← Finset.sum_filter_add_sum_filter_not (range R') P] at hpars
  have hsup_P : ∀ r : ℕ,
      ‖dyadicPrimeGridSum (2 * R') N r‖ ≤
        ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀ := by
    intro r
    unfold dyadicPrimeGridSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₀ hp₀ => ?_)
    have hpp : p₀.Prime := (mem_filter.mp hp₀).2
    have hlog : 0 ≤ Real.log p₀ := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg hlog]
  have hmaj_le :
      ∑ r ∈ (range R').filter P, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 ≤
        (((range R').filter P).card : ℝ) *
          (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 := by
    calc
      ∑ r ∈ (range R').filter P, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2
        ≤ ∑ _r ∈ (range R').filter P,
            (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 :=
          Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hsup_P r) 2
      _ = (((range R').filter P).card : ℝ) *
            (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmin_ge :
      (1 / 2 : ℝ) * ((R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) ≤
        ∑ r ∈ (range R').filter (fun r : ℕ => ¬ P r),
          ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
    linarith only [hpars, hmaj_le, hmeas]
  have hdiv := mul_le_mul_of_nonneg_left hmin_ge (by positivity : 0 ≤ 1 / (R' : ℝ))
  refine le_trans (le_of_eq ?_) hdiv
  field_simp [hR'_pos.ne']

/-! ## Part V: Phase-Retained Dual Eighth-Moment Cyclic Convolution Law & `s = 0` Floor -/

/-- **Exact dual eighth-moment cyclic pair-convolution identity on `ℤ / R' ℤ`:**
for every `R' > 0` and `f : ℕ → ℂ`, the fourth moment of the inverse DFT
`(1 / R') ∑_{r < R'} f(r) e(-K r / R')` equals `(R')^{-3}` times the `ℓ²` energy of the cyclic
pair-convolution `s ↦ ∑_{(r₁ + r₂) mod R' = s} f(r₁) f(r₂)`. -/
theorem sum_norm_pow_four_halfGrid_fourier_eq {R' : ℕ} (hR' : 0 < R') (f : ℕ → ℂ) :
    ∑ K ∈ range R',
        ‖(1 / (R' : ℂ)) * ∑ r ∈ range R', f r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 4 =
      (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ range R',
          ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            f ab.1 * f ab.2‖ ^ 2 := by
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
  let conv (s : ℕ) : ℂ :=
    ∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
      f ab.1 * f ab.2
  let c (s : ℕ) : ℂ := (starRingEnd ℂ) (conv s) / ((R' : ℂ) ^ 2)
  have hfourth : ∀ K : ℕ,
      ‖(1 / (R' : ℂ)) * ∑ r ∈ range R', f r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 4 =
        Complex.normSq (∑ s ∈ range R', c s * ex ((s : ℝ) * (K : ℝ) / (R' : ℝ))) := by
    intro K
    have hpow4 : ∀ w : ℂ, ‖w‖ ^ 4 = Complex.normSq ((starRingEnd ℂ) (w ^ 2)) := fun w => by
      rw [Complex.normSq_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
    rw [hpow4]
    congr 1
    -- Expand `w^2` over `(range R') ×ˢ (range R')` and group by `s = (r₁ + r₂) % R' ∈ range R'`.
    have hsq_expand :
        ((1 / (R' : ℂ)) * ∑ r ∈ range R', f r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))) ^ 2 =
          (1 / ((R' : ℂ) ^ 2)) *
            ∑ s ∈ range R', conv s * ex (-((K : ℝ) * (s : ℝ) / (R' : ℝ))) := by
      rw [mul_pow, one_div_pow, sq (∑ r ∈ range R', _), Finset.sum_mul]
      conv_lhs =>
        rhs
        arg 2
        ext r₁
        rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      congr 1
      -- Partition `(range R') ×ˢ (range R')` by `ab ↦ (ab.1 + ab.2) % R' ∈ range R'`.
      have hpart :
          (∑ ab ∈ (range R') ×ˢ (range R'),
              (f ab.1 * ex (-((K : ℝ) * (ab.1 : ℝ) / (R' : ℝ)))) *
                (f ab.2 * ex (-((K : ℝ) * (ab.2 : ℝ) / (R' : ℝ))))) =
            ∑ s ∈ range R',
              ∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
                (f ab.1 * f ab.2) * ex (-((K : ℝ) * (s : ℝ) / (R' : ℝ))) := by
        have hterm_mod : ∀ ab ∈ (range R') ×ˢ (range R'),
            (f ab.1 * ex (-((K : ℝ) * (ab.1 : ℝ) / (R' : ℝ)))) *
                (f ab.2 * ex (-((K : ℝ) * (ab.2 : ℝ) / (R' : ℝ)))) =
              (f ab.1 * f ab.2) *
                ex (-((K : ℝ) * (((ab.1 + ab.2) % R' : ℕ) : ℝ) / (R' : ℝ))) := by
          intro ab _
          set q_ab : ℕ := (ab.1 + ab.2) / R'
          set r_ab : ℕ := (ab.1 + ab.2) % R'
          have hdiv_mod : ab.1 + ab.2 = R' * q_ab + r_ab :=
            (Nat.div_add_mod (ab.1 + ab.2) R').symm
          have hex_eq :
              ex (-((K : ℝ) * (ab.1 : ℝ) / (R' : ℝ))) *
                  ex (-((K : ℝ) * (ab.2 : ℝ) / (R' : ℝ))) =
                ex (-((K : ℝ) * (r_ab : ℝ) / (R' : ℝ))) := by
            rw [← ex_add]
            have hsum_cast : (ab.1 : ℝ) + (ab.2 : ℝ) =
                (R' : ℝ) * (q_ab : ℝ) + (r_ab : ℝ) := by
              have hc : ((ab.1 + ab.2 : ℕ) : ℝ) = ((R' * q_ab + r_ab : ℕ) : ℝ) :=
                congrArg Nat.cast hdiv_mod
              push_cast at hc
              exact hc
            have hq_cast : ((-( (K : ℤ) * (q_ab : ℤ) ) : ℤ) : ℝ) = -(K : ℝ) * (q_ab : ℝ) := by
              push_cast; ring
            have harg :
                (-((K : ℝ) * (ab.1 : ℝ) / (R' : ℝ))) + (-((K : ℝ) * (ab.2 : ℝ) / (R' : ℝ))) =
                  (-((K : ℝ) * (r_ab : ℝ) / (R' : ℝ))) +
                    ((-( (K : ℤ) * (q_ab : ℤ) ) : ℤ) : ℝ) := by
              have h1 : (-((K : ℝ) * (ab.1 : ℝ) / (R' : ℝ))) + (-((K : ℝ) * (ab.2 : ℝ) / (R' : ℝ))) =
                  -((K : ℝ) * ((ab.1 : ℝ) + (ab.2 : ℝ)) / (R' : ℝ)) := by ring
              rw [h1, hsum_cast, hq_cast]
              field_simp [hR'r.ne']
              ring
            rw [harg, ex_add_int]
          calc
            (f ab.1 * ex (-((K : ℝ) * (ab.1 : ℝ) / (R' : ℝ)))) *
                (f ab.2 * ex (-((K : ℝ) * (ab.2 : ℝ) / (R' : ℝ))))
              = (f ab.1 * f ab.2) *
                  (ex (-((K : ℝ) * (ab.1 : ℝ) / (R' : ℝ))) *
                    ex (-((K : ℝ) * (ab.2 : ℝ) / (R' : ℝ)))) := by ring
            _ = _ := by rw [hex_eq]
        rw [Finset.sum_congr rfl hterm_mod]
        symm
        calc
          (∑ s ∈ range R',
              ∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
                (f ab.1 * f ab.2) * ex (-((K : ℝ) * (s : ℝ) / (R' : ℝ))))
            = ∑ s ∈ range R',
                ∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
                  (f ab.1 * f ab.2) * ex (-((K : ℝ) * (((ab.1 + ab.2) % R' : ℕ) : ℝ) / (R' : ℝ))) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ab hab => ?_
              rw [(mem_filter.mp hab).2]
          _ = _ := Finset.sum_fiberwise_of_maps_to
              (fun ab _ => mem_range.mpr (Nat.mod_lt _ hR')) _
      rw [hpart]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [conv]
      rw [Finset.sum_mul]
    rw [hsq_expand, map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, conj_ex]
    dsimp only [c]
    have hex_eq : ex (- -((K : ℝ) * (s : ℝ) / (R' : ℝ))) = ex ((s : ℝ) * (K : ℝ) / (R' : ℝ)) := by
      congr 1; ring
    rw [hex_eq]
    ring
  rw [Finset.sum_congr rfl fun K _ => hfourth K, sum_normSq_eq hR' le_rfl c]
  have hcs : ∀ s ∈ range R',
      Complex.normSq (c s) = ‖conv s‖ ^ 2 / ((R' : ℝ) ^ 4) := by
    intro s _
    dsimp only [c]
    rw [Complex.normSq_eq_norm_sq, norm_div, RingHomIsometric.norm_map, norm_pow,
      Complex.norm_natCast, div_pow, ← pow_mul]
  rw [Finset.sum_congr rfl hcs, ← Finset.sum_div]
  dsimp only [conv]
  field_simp [hR'r.ne']

private lemma dyadicPrimeGridSum_half_partner_sq_eq_conj {R' N r : ℕ}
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
    have hpartner :
        dyadicPrimeGridSum (2 * R') N (R' - r) =
          -(starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r) := by
      unfold dyadicPrimeGridSum
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_mul, Complex.conj_ofReal, conj_ex]
      have hodd : ¬ (2 ∣ p) := odd_of_mem_dyadic_primes hN hp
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
        rw [harg, ex_add_int, ex_add, ex_half_eq_neg_one, mul_neg_one]
      rw [hex_p]
      ring
    rw [hpartner, neg_sq, map_pow]

/-- **Zero-shift conjugation floor for the dual eighth moment:**
for `N ≥ 2`, `R' > 0`, and any negation-symmetric minor-arc predicate `Q`
(`∀ r < R', Q ((R' - r) % R') ↔ Q r`), the `s = 0` cyclic convolution slice of `1_Q · S²` evaluates
identically to `∑_{r < R', Q r} ‖S(r)‖⁴`, yielding the unconditional lower bound
`(1 / R'^3) (∑_{r < R', Q r} ‖S(r)‖⁴)² ≤ ∑_{K < R'} ‖M(2 K)‖⁴`. -/
theorem sum_norm_pow_four_halfGrid_minorArc_ge_zero_shift {R' N : ℕ}
    (hR' : 0 < R') (hN : 2 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] (hQsym : ∀ r < R', Q ((R' - r) % R') ↔ Q r) :
    (1 / ((R' : ℝ) ^ 3)) *
        (∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4) ^ 2 ≤
      ∑ K ∈ range R',
        ‖(1 / (R' : ℂ)) *
          ∑ r ∈ (range R').filter Q,
            dyadicPrimeGridSum (2 * R') N r ^ 2 *
              ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 4 := by
  let f (r : ℕ) : ℂ := if Q r then dyadicPrimeGridSum (2 * R') N r ^ 2 else 0
  have hrew : ∀ K : ℕ,
      (∑ r ∈ (range R').filter Q,
          dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))) =
        ∑ r ∈ range R', f r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := fun K => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [f]
    split_ifs <;> ring
  simp_rw [hrew]
  rw [sum_norm_pow_four_halfGrid_fourier_eq hR' f]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h0_mem : 0 ∈ range R' := mem_range.mpr hR'
  have h0_le := Finset.single_le_sum
    (f := fun s : ℕ =>
      ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
        f ab.1 * f ab.2‖ ^ 2)
    (fun _ _ => sq_nonneg _) h0_mem
  refine le_trans ?_ h0_le
  -- Biject `((range R') ×ˢ (range R')).filter ((r₁ + r₂) % R' = 0)` with `range R'` via `r ↦ (r, (R' - r) % R')`.
  have hzero_slice :
      ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = 0) =
        (range R').map
          ⟨fun r => (r, (R' - r) % R'), fun a b h => (Prod.mk.inj h).1⟩ := by
    ext ab
    simp only [mem_filter, mem_product, mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨ha, hb⟩, hmod0⟩
      refine ⟨ab.1, ha, Prod.ext rfl ?_⟩
      rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
      · rw [h0, zero_add] at hmod0
        have hb0 : ab.2 = 0 := by
          rw [Nat.mod_eq_of_lt hb] at hmod0; exact hmod0
        rw [h0, hb0, Nat.sub_zero, Nat.mod_self]
      · have hmod_sub : (R' - ab.1) % R' = R' - ab.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod_sub]
        have hsum_pos : 0 < ab.1 + ab.2 := by omega
        have hsum_lt : ab.1 + ab.2 < 2 * R' := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod0
        have hk1 : k = 1 := by nlinarith only [hsum_pos, hsum_lt, hk]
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
    dsimp only [f]
    by_cases hQr : Q r
    · have hQp : Q ((R' - r) % R') := (hQsym r hr_lt).mpr hQr
      rw [if_pos hQr, if_pos hQp, if_pos hQr, dyadicPrimeGridSum_half_partner_sq_eq_conj hR' hN hr_lt,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
    · rw [if_neg hQr, if_neg hQr, zero_mul]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter]
  have hcast_sum :
      (∑ r ∈ (range R').filter Q, (((‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 : ℝ)) : ℂ)) =
        (((∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicGoldbachWeight_eq_zero_of_odd
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.odd_target_minorArc_re_eq_neg_majorArc_re
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.omitted_half_arc_odd_target_minorArc_neg
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.truncatedSingularSeries_odd_eq_dyadic_tail
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicPrimeGridSum_add_half
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.minorArcFourier_odd_eq_zero_of_half_periodic
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.minorArcFourier_even_eq_halfGrid
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_dyadicPrimeGridSum_halfGrid
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.hausdorff_young_minorArc_lower_bound
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.hausdorff_young_halfGrid_minorArc_obstruction
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_pow_four_halfGrid_fourier_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_pow_four_halfGrid_minorArc_ge_zero_shift
