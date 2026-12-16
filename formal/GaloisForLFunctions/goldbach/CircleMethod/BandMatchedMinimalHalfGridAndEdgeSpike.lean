import GaloisForLFunctions.goldbach.CircleMethod.MinorArcL2Obstruction

/-!
# Lossless `4×`-Compressed Band-Matched Circle Method (`R' = N - 1`), Bijective In-Band Goldbach Parseval, and Band-Edge Eighth-Moment Floor

In `MinorArcL2Obstruction`, `dyadicGoldbach_eq_grid_fourier` required a full circle-method grid
`R > 4 N`, leaving more than `3 / 4` of the spectrum outside the active even dyadic Goldbach band.
For `N ≥ 2`, every prime `p ∈ (N, 2 N]` is odd and satisfies `N + 1 ≤ p ≤ 2 N - 1`, confining all
dyadic prime-pair sums `2 K` to the `N - 1` half-targets `K ∈ [N + 1, 2 N - 1]`.

This module establishes the lossless `4×` compression of the dyadic discrete circle method down to
`R' = N - 1` (`R = 2 (N - 1)`) and proves the resulting in-band barriers:

1. **Exact `[N + 1, 2 N - 1]` support, antipodal inversion, and minimal half-grid Fourier identity
   (`dyadicGoldbachWeight_even_eq_zero_outside_band`, `dyadicPrimeGridSum_add_half`,
   `dyadicGoldbach_eq_minimal_halfGrid_fourier`):**
   `dyadicGoldbachWeight N (2 K) = 0` for all `K ≤ N` and `K ≥ 2 N` (`N ≥ 2`), while for every
   `R' ≥ N - 1` (`0 < R'`) and `K ∈ [N + 1, 2 N - 1]`, the half-grid Fourier transform on `range R'`
   recovers `dyadicGoldbachWeight N (2 K)` with zero aliasing error.

2. **Unaliased minimal half-grid Parseval & bijective in-band Goldbach second-moment identity
   (`sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid`, `sum_sq_inBand_dyadicGoldbachWeight_eq`):**
   Half-grid Parseval `(1 / R') ∑_{r < R'} ‖S_{2 R', N}(r)‖² = ∑_{N < p ≤ 2 N} (log p)²` holds all
   the way down to `N ≤ 2 R'` (including `R' = N - 1` for all `N ≥ 2`), and at `R' = N - 1`
   (`N ≥ 3`) the `N - 1` in-band Goldbach targets satisfy
   `∑_{K ∈ Icc (N + 1) (2 N - 1)} (dyadicGoldbachWeight N (2 K))² = (1 / (N - 1)) ∑_{r < N - 1} ‖S_{2 (N - 1), N}(r)‖⁴`
   with zero out-of-band leakage.

3. **Compressed half-grid `L²` obstruction & band-edge `Ω(N⁴)` eighth-moment spike
   (`minimalHalfGrid_minorArc_l2_obstruction`, `dyadicGoldbachWeight_bandEdge_le`,
   `bandEdge_zeroMode_minorArc_eighth_moment_ge`):**
   Even at `R' = N - 1`, single-target `L²` domination still requires `|P_maj| = Ω(log N)`, while at
   the in-band boundary target `K = N + 1` (`2 K = 2 N + 2`), `dyadicGoldbachWeight N (2 (N + 1)) ≤ (log (N + 1))²`
   forces the principal zero-mode minor-arc eighth moment to remain `≥ max(0, Δ₀ - (log (N + 1))²)⁴`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact `[N + 1, 2 N - 1]` Even-Target Support and Minimal Half-Grid Fourier Identity -/

/-- Half-grid minor-arc Fourier transform on `range R'` (`R = 2 R'`). -/
def bandHalfGridMinorArcFourier (R' N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (K : ℕ) : ℂ :=
  (1 / (R' : ℂ)) *
    ∑ r ∈ (range R').filter Q,
      dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))

private lemma dyadic_prime_odd_and_bounds {N p : ℕ} (hN : 2 ≤ N)
    (hp : p ∈ (Ioc N (2 * N)).filter Nat.Prime) :
    N + 1 ≤ p ∧ p ≤ 2 * N - 1 ∧ p % 2 = 1 := by
  obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
  obtain ⟨hgt, hle⟩ := mem_Ioc.mp hmem
  have hne_2N : p ≠ 2 * N := by
    intro heq
    subst heq
    have h2dvd : 2 ∣ 2 * N := ⟨N, rfl⟩
    rcases (Nat.dvd_prime hpr).mp h2dvd with h1 | hEq <;> omega
  have hodd : p % 2 = 1 := by
    by_contra hmod
    have h2dvd : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases (Nat.dvd_prime hpr).mp h2dvd with h1 | hEq <;> omega
  exact ⟨by omega, by omega, hodd⟩

private lemma ex_half_eq_neg_one_band : ex (1 / 2 : ℝ) = -1 := by
  have hsum := sum_ex_mul_div (R := 2) (by norm_num) (d := 1) (by norm_num)
  rw [if_neg one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 : ex (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 1 := by
    have : (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 0 := by norm_num
    rw [this, ex_zero]
  have h1 : ex (((1 : ℤ) : ℝ) * (1 : ℕ) / (2 : ℕ)) = ex (1 / 2 : ℝ) := by
    congr 1; norm_num
  rw [h0, h1] at hsum
  linear_combination hsum

/-- **Exact even-target support band `[N + 1, 2 N - 1]`:**
for `N ≥ 2`, `dyadicGoldbachWeight N (2 K)` vanishes identically whenever `K ≤ N` or `2 N ≤ K`. -/
theorem dyadicGoldbachWeight_even_eq_zero_outside_band {N K : ℕ} (hN : 2 ≤ N)
    (hout : K ≤ N ∨ 2 * N ≤ K) :
    dyadicGoldbachWeight N (2 * K) = 0 := by
  unfold dyadicGoldbachWeight
  refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
  refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
  obtain ⟨hp₂_in, hsum⟩ := mem_filter.mp hp₂
  obtain ⟨h1_lo, h1_hi, _⟩ := dyadic_prime_odd_and_bounds hN hp₁
  obtain ⟨h2_lo, h2_hi, _⟩ := dyadic_prime_odd_and_bounds hN hp₂_in
  exfalso
  rcases hout with hle | hge <;> omega

/-- **Antipodal half-period parity inversion of `dyadicPrimeGridSum` (`N ≥ 2`):**
every prime in `(N, 2 N]` is odd, so shifting `r` by `R'` on `R = 2 R'` flips the sign. -/
theorem dyadicPrimeGridSum_add_half {R' N : ℕ} (hR' : 0 < R') (hN : 2 ≤ N) (r : ℕ) :
    dyadicPrimeGridSum (2 * R') N (r + R') = -dyadicPrimeGridSum (2 * R') N r := by
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'.ne'
  unfold dyadicPrimeGridSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨_, _, hodd⟩ := dyadic_prime_odd_and_bounds hN hp
  have hp_eq : p = 2 * (p / 2) + 1 := by omega
  have hex_neg :
      ex ((p : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ)) =
        -ex ((p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
    have harg :
        (p : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ) =
          ((p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) + (1 / 2 : ℝ)) +
            (((p / 2 : ℕ) : ℤ) : ℝ) := by
      have hp_cast : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
        conv_lhs => rw [hp_eq]
        push_cast; ring
      have hz_cast : (((p / 2 : ℕ) : ℤ) : ℝ) = ((p / 2 : ℕ) : ℝ) := by norm_cast
      have h1 : (p : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ) =
          (p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) +
            (p : ℝ) * (R' : ℝ) / ((2 * R' : ℕ) : ℝ) := by push_cast; ring
      rw [h1]
      have h2 : (p : ℝ) * (R' : ℝ) / ((2 * R' : ℕ) : ℝ) = (p : ℝ) / 2 := by
        push_cast; field_simp [hR'r]
      rw [h2, hz_cast, hp_cast]
      ring
    rw [harg, ex_add_int, ex_add, ex_half_eq_neg_one_band]
    ring
  rw [hex_neg]
  ring

/-- **Lossless `4×`-compressed minimal half-grid circle-method identity:**
for every `N ≥ 2`, every `R' > 0` with `N - 1 ≤ R'` (including the minimal band-matched modulus
`R' = N - 1`), and every active half-target `K ∈ Icc (N + 1) (2 * N - 1)`, the half-grid Fourier
transform on `range R'` recovers `dyadicGoldbachWeight N (2 * K)` exactly. -/
theorem dyadicGoldbach_eq_minimal_halfGrid_fourier {R' N K : ℕ}
    (hN : 2 ≤ N) (hR'0 : 0 < R') (hNR' : N - 1 ≤ R')
    (hK : K ∈ Icc (N + 1) (2 * N - 1)) :
    (dyadicGoldbachWeight N (2 * K) : ℂ) =
      (1 / (R' : ℂ)) *
        ∑ r ∈ range R',
          dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
  obtain ⟨hK_lo, hK_hi⟩ := mem_Icc.mp hK
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hexp : ∀ r ∈ range R',
      dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
    intro r _
    unfold dyadicPrimeGridSum
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    have hph :
        ex ((p₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
            ex ((p₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
            ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) =
          ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      field_simp [hR'r]
      ring
    rw [Complex.ofReal_mul]
    calc
      (Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
          ((Real.log p₂ : ℂ) * ex ((p₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) *
          ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))
        = (Real.log p₁ : ℂ) * (Real.log p₂ : ℂ) *
            (ex ((p₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
              ex ((p₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
              ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))) := by ring
      _ = ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)) *
            ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
          rw [hph]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ p₁ ∈ P,
      ∑ r ∈ range R', ∑ p₂ ∈ P,
        ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
          ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) =
      (R' : ℂ) * ∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ = 2 * K),
        ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) := by
    intro p₁ hp₁
    rw [Finset.sum_comm]
    obtain ⟨h1_lo, h1_hi, h1_odd⟩ := dyadic_prime_odd_and_bounds hN hp₁
    have hinner2 : ∀ p₂ ∈ P,
        ∑ r ∈ range R',
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) =
        (R' : ℂ) * (if p₁ + p₂ = 2 * K then ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) else 0) := by
      intro p₂ hp₂
      obtain ⟨h2_lo, h2_hi, h2_odd⟩ := dyadic_prime_odd_and_bounds hN hp₂
      let J : ℕ := (p₁ + p₂) / 2
      have h2J : p₁ + p₂ = 2 * J := by dsimp only [J]; omega
      have hJ_lo : N + 1 ≤ J := by dsimp only [J]; omega
      have hJ_hi : J ≤ 2 * N - 1 := by dsimp only [J]; omega
      have harg_J : ∀ r : ℕ,
          (((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) =
            (((J : ℤ) - (K : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R' : ℝ) := fun r => by
        have hc : ((p₁ + p₂ : ℕ) : ℝ) = 2 * (J : ℝ) := by exact_mod_cast h2J
        rw [hc]
        push_cast
        field_simp [hR'r]
      simp_rw [harg_J, ← Finset.mul_sum]
      have hsum_ex := sum_ex_mul_div (R := R') hR'0 (d := (J : ℤ) - (K : ℤ))
        (abs_lt.mpr ⟨by omega, by omega⟩)
      have hiff : ((J : ℤ) - (K : ℤ) = 0) ↔ p₁ + p₂ = 2 * K := by omega
      by_cases heq : p₁ + p₂ = 2 * K
      · rw [if_pos (hiff.mpr heq)] at hsum_ex
        rw [hsum_ex, if_pos heq, mul_comm]
      · rw [if_neg (fun h => heq (hiff.mp h))] at hsum_ex
        rw [hsum_ex, if_neg heq, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner2, ← Finset.mul_sum, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, one_div, inv_mul_cancel_left₀ hR'c]
  unfold dyadicGoldbachWeight
  push_cast
  rfl

/-! ## §2. Minimal Half-Grid Parseval and Bijective In-Band Goldbach Second-Moment Identity -/

/-- **Unaliased minimal half-grid Parseval identity (`N ≤ 2 R'`):**
because odd primes `p = 2 m + 1 ∈ [N + 1, 2 N - 1]` have half-indices `m` of span `< N / 2 ≤ R'`,
exact half-grid Parseval holds for every `R' > 0` with `N ≤ 2 R'` (including `R' = N - 1` for all
`N ≥ 2`). -/
theorem sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid {R' N : ℕ}
    (hN : 2 ≤ N) (hR'0 : 0 < R') (hNR' : N ≤ 2 * R') :
    (1 / (R' : ℝ)) * ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 =
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  let P := (Ioc N (2 * N)).filter Nat.Prime
  apply Complex.ofReal_injective
  push_cast
  have hnorm_term : ∀ r : ℕ,
      (‖dyadicPrimeGridSum (2 * R') N r‖ : ℂ) ^ 2 =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ)) := by
    intro r
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold dyadicPrimeGridSum
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_ex]
    have hex_diff :
        ex ((p₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
            ex (-((p₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) =
          ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ)) := by
      rw [← ex_add]
      congr 1; ring
    calc
      (Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
          ((Real.log p₂ : ℂ) * ex (-((p₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))))
        = ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)) *
            (ex ((p₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
              ex (-((p₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)))) := by ring
      _ = (((Real.log p₁ * Real.log p₂ : ℝ)) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ)) := by
          rw [hex_diff, Complex.ofReal_mul]
  simp_rw [hnorm_term]
  rw [Finset.sum_comm]
  have hcomm_inner :
      (∑ p₁ ∈ P, ∑ r ∈ range R', ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ))) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ r ∈ range R',
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm_inner]
  have horth : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      (∑ r ∈ range R',
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ))) =
        if p₁ = p₂ then (R' : ℂ) * (((Real.log p₁ ^ 2 : ℝ)) : ℂ) else 0 := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨h1_lo, h1_hi, h1_odd⟩ := dyadic_prime_odd_and_bounds hN hp₁
    obtain ⟨h2_lo, h2_hi, h2_odd⟩ := dyadic_prime_odd_and_bounds hN hp₂
    let m₁ : ℕ := p₁ / 2
    let m₂ : ℕ := p₂ / 2
    have hm1_eq : p₁ = 2 * m₁ + 1 := by dsimp only [m₁]; omega
    have hm2_eq : p₂ = 2 * m₂ + 1 := by dsimp only [m₂]; omega
    have harg_m : ∀ r : ℕ,
        (((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ) =
          (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R' : ℝ) := fun r => by
      have hc1 : (p₁ : ℝ) = 2 * (m₁ : ℝ) + 1 := by exact_mod_cast hm1_eq
      have hc2 : (p₂ : ℝ) = 2 * (m₂ : ℝ) + 1 := by exact_mod_cast hm2_eq
      rw [hc1, hc2]
      push_cast
      field_simp [hR'r]
      ring
    simp_rw [harg_m, ← Finset.mul_sum]
    have hsum_ex := sum_ex_mul_div (R := R') hR'0 (d := (m₁ : ℤ) - (m₂ : ℤ))
      (abs_lt.mpr ⟨by dsimp only [m₁, m₂]; omega, by dsimp only [m₁, m₂]; omega⟩)
    have hiff : ((m₁ : ℤ) - (m₂ : ℤ) = 0) ↔ p₁ = p₂ := by
      dsimp only [m₁, m₂]; omega
    by_cases heq : p₁ = p₂
    · rw [if_pos (hiff.mpr heq)] at hsum_ex
      rw [hsum_ex, if_pos heq]
      subst heq
      push_cast; ring
    · rw [if_neg (fun h => heq (hiff.mp h))] at hsum_ex
      rw [hsum_ex, if_neg heq, mul_zero]
  have hdiag : ∀ p₁ ∈ P,
      (∑ p₂ ∈ P,
          ∑ r ∈ range R',
            ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
              ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (r : ℝ)) / ((2 * R' : ℕ) : ℝ))) =
        (R' : ℂ) * (((Real.log p₁ ^ 2 : ℝ)) : ℂ) := by
    intro p₁ hp₁
    rw [Finset.sum_congr rfl fun p₂ hp₂ => horth p₁ hp₁ p₂ hp₂]
    have hite : ∀ p₂ ∈ P,
        (if p₁ = p₂ then (R' : ℂ) * (((Real.log p₁ ^ 2 : ℝ)) : ℂ) else 0) =
          if p₂ = p₁ then (R' : ℂ) * (((Real.log p₁ ^ 2 : ℝ)) : ℂ) else 0 := by
      intro p₂ _
      by_cases h : p₁ = p₂
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' P p₁]
    simp [hp₁]
  rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]
  field_simp [hR'c]
  push_cast
  rfl

/-- **Bijective in-band Goldbach second-moment Parseval identity at `R' = N - 1` (`N ≥ 3`):**
because `[N + 1, 2 N - 1]` has cardinality `N - 1 = R'` and zero out-of-band frequencies, the sum
of squares of `dyadicGoldbachWeight N (2 K)` over all active targets equals the fourth moment of
`dyadicPrimeGridSum (2 (N - 1)) N` on `range (N - 1)`. -/
theorem sum_sq_inBand_dyadicGoldbachWeight_eq {N : ℕ} (hN : 3 ≤ N) :
    ∑ K ∈ Icc (N + 1) (2 * N - 1), (dyadicGoldbachWeight N (2 * K)) ^ 2 =
      (1 / ((N - 1 : ℕ) : ℝ)) *
        ∑ r ∈ range (N - 1), ‖dyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 4 := by
  let R' : ℕ := N - 1
  have hR'0 : 0 < R' := by dsimp only [R']; omega
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  apply Complex.ofReal_injective
  push_cast
  have hbij :
      (∑ K ∈ Icc (N + 1) (2 * N - 1), (((dyadicGoldbachWeight N (2 * K)) : ℂ) ^ 2)) =
        ∑ u ∈ range R', (((dyadicGoldbachWeight N (2 * (N + 1 + u))) : ℂ) ^ 2) := by
    refine Finset.sum_bij' (fun K _ => K - (N + 1)) (fun u _ => N + 1 + u)
      (fun K hK => ?_) (fun u hu => ?_) (fun K hK => ?_) (fun u _ => ?_) (fun K hK => ?_)
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hK
      rw [mem_range]; dsimp only [R']; omega
    · have hu_lt := mem_range.mp hu
      rw [mem_Icc]; dsimp only [R'] at hu_lt; omega
    · obtain ⟨h1, _⟩ := mem_Icc.mp hK; omega
    · omega
    · obtain ⟨h1, _⟩ := mem_Icc.mp hK
      rw [show N + 1 + (K - (N + 1)) = K by omega]
  rw [hbij]
  have hterm : ∀ u ∈ range R',
      (((dyadicGoldbachWeight N (2 * (N + 1 + u))) : ℂ) ^ 2) =
        ((1 / (R' : ℂ)) ^ 2) *
          ∑ r₁ ∈ range R', ∑ r₂ ∈ range R',
            (dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
              (starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r₂ ^ 2)) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ)) := by
    intro u hu
    have hu_lt := mem_range.mp hu
    have hK_mem : N + 1 + u ∈ Icc (N + 1) (2 * N - 1) := by
      rw [mem_Icc]; dsimp only [R'] at hu_lt; omega
    have hfour := dyadicGoldbach_eq_minimal_halfGrid_fourier (R' := R') (by omega) hR'0 le_rfl hK_mem
    have hreal_sq :
        (((dyadicGoldbachWeight N (2 * (N + 1 + u))) : ℂ) ^ 2) =
          ((dyadicGoldbachWeight N (2 * (N + 1 + u))) : ℂ) *
            (starRingEnd ℂ) ((dyadicGoldbachWeight N (2 * (N + 1 + u))) : ℂ) := by
      rw [Complex.conj_ofReal, sq]
    rw [hreal_sq, hfour, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
    have hmul_pull :
        ((1 / (R' : ℂ)) * ∑ r₁ ∈ range R',
            dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
              ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ)))) *
          ((1 / (R' : ℂ)) * ∑ r₂ ∈ range R',
            (starRingEnd ℂ)
              (dyadicPrimeGridSum (2 * R') N r₂ ^ 2 *
                ex (-(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ))))) =
        ((1 / (R' : ℂ)) ^ 2) *
          ((∑ r₁ ∈ range R',
              dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
                ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ)))) *
            (∑ r₂ ∈ range R',
              (starRingEnd ℂ)
                (dyadicPrimeGridSum (2 * R') N r₂ ^ 2 *
                  ex (-(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ)))))) := by ring
    rw [hmul_pull, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [map_mul, conj_ex]
    have hph :
        ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ))) *
            ex (- -(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ))) =
          ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ)) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      ring
    calc
      dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
          ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ))) *
          ((starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r₂ ^ 2) *
            ex (- -(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ))))
        = (dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
            (starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r₂ ^ 2)) *
            (ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ))) *
              ex (- -(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ)))) := by ring
      _ = _ := by rw [hph]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hcomm2 :
      (∑ r₁ ∈ range R', ∑ u ∈ range R', ∑ r₂ ∈ range R',
          (dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
            (starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r₂ ^ 2)) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ))) =
        ∑ r₁ ∈ range R', ∑ r₂ ∈ range R', ∑ u ∈ range R',
          ((dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
            (starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r₂ ^ 2)) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm2]
  have horth : ∀ r₁ ∈ range R',
      (∑ r₂ ∈ range R', ∑ u ∈ range R',
          ((dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
            (starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r₂ ^ 2)) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ))) =
        (R' : ℂ) * (((‖dyadicPrimeGridSum (2 * R') N r₁‖ ^ 4 : ℝ)) : ℂ) := by
    intro r₁ hr₁
    have hr1_lt := mem_range.mp hr₁
    have hrow : ∀ r₂ ∈ range R',
        (∑ u ∈ range R',
            ((dyadicPrimeGridSum (2 * R') N r₁ ^ 2 *
              (starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r₂ ^ 2)) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ))) =
          if r₂ = r₁ then (R' : ℂ) * (((‖dyadicPrimeGridSum (2 * R') N r₁‖ ^ 4 : ℝ)) : ℂ) else 0 := by
      intro r₂ hr₂
      have hr2_lt := mem_range.mp hr₂
      rw [← Finset.mul_sum]
      have hsum_ex := sum_ex_mul_div (R := R') hR'0 (d := (r₂ : ℤ) - (r₁ : ℤ))
        (abs_lt.mpr ⟨by omega, by omega⟩)
      by_cases heq : r₂ = r₁
      · subst heq
        rw [if_pos (sub_self _)] at hsum_ex
        rw [hsum_ex, if_pos rfl]
        have hex0 : ex ((((r₂ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) = 1 := by
          have : ((((r₂ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) = 0 := by
            push_cast; ring
          rw [this, ex_zero]
        rw [hex0, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
        push_cast; ring
      · have hzne : (r₂ : ℤ) - (r₁ : ℤ) ≠ 0 := by omega
        rw [if_neg hzne] at hsum_ex
        rw [hsum_ex, if_neg heq, mul_zero]
    rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq' (range R') r₁]
    simp [hr₁]
  rw [Finset.sum_congr rfl horth, ← Finset.mul_sum]
  dsimp only [R'] at hR'c ⊢
  field_simp [hR'c]
  push_cast
  rfl

/-! ## §3. Compressed Half-Grid `L²` Barrier and Band-Edge `Ω(N⁴)` Eighth-Moment Spike -/

private lemma norm_dyadicPrimeGridSum_le (R N r : ℕ) :
    ‖dyadicPrimeGridSum R N r‖ ≤ ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p := by
  unfold dyadicPrimeGridSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hpr : p.Prime := (mem_filter.mp hp).2
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg hlog]

/-- **Single-target minor-arc `L²` obstruction on the `4×`-compressed half-grid:**
for any `N ≥ 2` and `R' > 0` with `N ≤ 2 R'` (including `R' = N - 1`), any major-arc predicate `P`
on `range R'` satisfying `2 |filter P| (∑ log p)² ≤ R' ∑ (log p)²` cannot dominate the minor-arc
`L²` energy at any target `K`. -/
theorem minimalHalfGrid_minorArc_l2_obstruction {R' N : ℕ}
    (hN : 2 ≤ N) (hR'0 : 0 < R') (hNR' : N ≤ 2 * R')
    (P : ℕ → Prop) [DecidablePred P]
    (hmeas : 2 * (((range R').filter P).card : ℝ) *
        (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 ≤
      (R' : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2)
    (K : ℕ) :
    (∑ r ∈ (range R').filter P,
        dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))).re ≤
      ∑ r ∈ (range R').filter (fun r => ¬ P r),
        ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hhalf := minorArc_l2_domination_requires_half_energy (range R') P
    (dyadicPrimeGridSum (2 * R') N) (fun r => ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))))
    (fun r _ => (norm_ex _).le) hlt
  have hpars := sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid hN hR'0 hNR'
  have hR'r : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'0
  have hpars_mul :
      ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 =
        (R' : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
    rw [← hpars]
    field_simp [hR'r.ne']
  rw [hpars_mul] at hhalf
  have hsup :
      ∑ r ∈ (range R').filter P, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 ≤
        (((range R').filter P).card : ℝ) *
          (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 := by
    calc
      ∑ r ∈ (range R').filter P, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2
        ≤ ∑ _r ∈ (range R').filter P,
            (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 :=
          Finset.sum_le_sum fun r _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_dyadicPrimeGridSum_le (2 * R') N r) 2
      _ = (((range R').filter P).card : ℝ) *
            (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  linarith only [hhalf, hsup, hmeas]

/-- **In-band boundary target cap (`K = N + 1`, `2 K = 2 N + 2`):**
`p₁ + p₂ = 2 (N + 1)` with `p₁, p₂ ∈ (N, 2 N]` admits at most the single diagonal pair
`(N + 1, N + 1)`, so `dyadicGoldbachWeight N (2 * (N + 1)) ≤ (log (N + 1))²`. -/
theorem dyadicGoldbachWeight_bandEdge_le (N : ℕ) :
    dyadicGoldbachWeight N (2 * (N + 1)) ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  let P := (Ioc N (2 * N)).filter Nat.Prime
  unfold dyadicGoldbachWeight
  have houter : ∀ p₁ ∈ P,
      (∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ = 2 * (N + 1)),
          Real.log p₁ * Real.log p₂) =
        if p₁ = N + 1 then Real.log ((N + 1 : ℕ) : ℝ) ^ 2 else 0 := by
    intro p₁ hp₁
    have hp1_gt : N < p₁ := (mem_Ioc.mp (mem_filter.mp hp₁).1).1
    by_cases hp1_eq : p₁ = N + 1
    · subst hp1_eq
      rw [if_pos rfl]
      have hsub : P.filter (fun p₂ => (N + 1) + p₂ = 2 * (N + 1)) = {N + 1} := by
        ext p₂
        simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨_, hs⟩ => by omega, fun h => by subst h; exact ⟨hp₁, by omega⟩⟩
      rw [hsub, Finset.sum_singleton, sq]
    · rw [if_neg hp1_eq]
      refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
      obtain ⟨hp₂_in, hsum⟩ := mem_filter.mp hp₂
      have hp2_gt : N < p₂ := (mem_Ioc.mp (mem_filter.mp hp₂_in).1).1
      exfalso; omega
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq' P (N + 1)]
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- **Band-edge `Ω(N⁴)` zero-mode minor-arc eighth-moment spike at `R' = N - 1` (`N ≥ 3`):**
despite eliminating all out-of-band frequencies, the boundary target `K = N + 1` forces the in-band
minor-arc eighth moment around the principal `r = 0` major arc to satisfy
`max(0, (1 / (N - 1)) (∑_{N < p ≤ 2 N} log p)² - (log (N + 1))²)⁴ ≤ ∑_{K ∈ Icc (N + 1) (2 N - 1)} ‖bandHalfGridMinorArcFourier (N - 1) N (· ≠ 0) K‖⁴`. -/
theorem bandEdge_zeroMode_minorArc_eighth_moment_ge {N : ℕ} (hN : 3 ≤ N) :
    max (0 : ℝ)
        ((1 / ((N - 1 : ℕ) : ℝ)) *
            (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 -
          (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ^ 4 ≤
      ∑ K ∈ Icc (N + 1) (2 * N - 1),
        ‖bandHalfGridMinorArcFourier (N - 1) N (fun r => r ≠ 0) K‖ ^ 4 := by
  let R' : ℕ := N - 1
  have hR'0 : 0 < R' := by dsimp only [R']; omega
  have hK_mem : N + 1 ∈ Icc (N + 1) (2 * N - 1) := by rw [mem_Icc]; omega
  have hfour := dyadicGoldbach_eq_minimal_halfGrid_fourier (R' := R') (by omega) hR'0 le_rfl hK_mem
  have hsplit :
      (∑ r ∈ range R',
          dyadicPrimeGridSum (2 * R') N r ^ 2 *
            ex (-(((N + 1 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ)))) =
        (dyadicPrimeGridSum (2 * R') N 0 ^ 2 *
            ex (-(((N + 1 : ℕ) : ℝ) * (0 : ℕ) / (R' : ℝ)))) +
          ∑ r ∈ (range R').filter (fun r => r ≠ 0),
            dyadicPrimeGridSum (2 * R') N r ^ 2 *
              ex (-(((N + 1 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (range R') (fun r => r = 0)
      (fun r => dyadicPrimeGridSum (2 * R') N r ^ 2 *
        ex (-(((N + 1 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ))))).symm
    have h0_set : (range R').filter (fun r => r = 0) = {0} := by
      ext r; simp only [mem_filter, mem_range, mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by subst h; exact hR'0, h⟩⟩
    rw [h0_set, Finset.sum_singleton] at hpart
    exact hpart
  have hS0 :
      dyadicPrimeGridSum (2 * R') N 0 ^ 2 *
          ex (-(((N + 1 : ℕ) : ℝ) * (0 : ℕ) / (R' : ℝ))) =
        (((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 : ℝ) : ℂ) := by
    have hex0 : ex (-(((N + 1 : ℕ) : ℝ) * (0 : ℕ) / (R' : ℝ))) = 1 := by
      have : (-(((N + 1 : ℕ) : ℝ) * (0 : ℕ) / (R' : ℝ))) = 0 := by push_cast; ring
      rw [this, ex_zero]
    rw [hex0, mul_one]
    have hsum0 : dyadicPrimeGridSum (2 * R') N 0 =
        (((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) : ℝ) : ℂ) := by
      unfold dyadicPrimeGridSum
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [ex_zero]
    rw [hsum0]
    push_cast; rfl
  rw [hsplit, hS0, mul_add (1 / (R' : ℂ))] at hfour
  change (dyadicGoldbachWeight N (2 * (N + 1)) : ℂ) =
    (1 / (R' : ℂ)) * (((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 : ℝ) : ℂ) +
      bandHalfGridMinorArcFourier R' N (fun r => r ≠ 0) (N + 1) at hfour
  have hre := congrArg Complex.re hfour
  have hR'0_re :
      ((1 / (R' : ℂ)) *
          (((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 : ℝ) : ℂ)).re =
        (1 / (R' : ℝ)) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 := by
    have hc : (1 / (R' : ℂ)) = (((1 / (R' : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [Complex.ofReal_re, Complex.add_re, hR'0_re] at hre
  have hedge := dyadicGoldbachWeight_bandEdge_le N
  have hneg_re_le :
      -(bandHalfGridMinorArcFourier R' N (fun r => r ≠ 0) (N + 1)).re ≤
        ‖bandHalfGridMinorArcFourier R' N (fun r => r ≠ 0) (N + 1)‖ := by
    rw [← Complex.neg_re]
    exact (Complex.re_le_norm _).trans_eq (norm_neg _)
  have hmax_le :
      max (0 : ℝ)
          ((1 / (R' : ℝ)) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 -
            (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ≤
        ‖bandHalfGridMinorArcFourier R' N (fun r => r ≠ 0) (N + 1)‖ :=
    max_le (norm_nonneg _) (by linarith only [hre, hedge, hneg_re_le])
  have hpow4 :
      max (0 : ℝ)
          ((1 / (R' : ℝ)) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 -
            (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ^ 4 ≤
        ‖bandHalfGridMinorArcFourier R' N (fun r => r ≠ 0) (N + 1)‖ ^ 4 :=
    pow_le_pow_left₀ (le_max_left 0 _) hmax_le 4
  exact hpow4.trans
    (Finset.single_le_sum (f := fun K =>
        ‖bandHalfGridMinorArcFourier R' N (fun r => r ≠ 0) K‖ ^ 4)
      (fun _ _ => by positivity) hK_mem)

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicGoldbachWeight_even_eq_zero_outside_band
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicPrimeGridSum_add_half
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicGoldbach_eq_minimal_halfGrid_fourier
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_sq_inBand_dyadicGoldbachWeight_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.minimalHalfGrid_minorArc_l2_obstruction
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicGoldbachWeight_bandEdge_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.bandEdge_zeroMode_minorArc_eighth_moment_ge
