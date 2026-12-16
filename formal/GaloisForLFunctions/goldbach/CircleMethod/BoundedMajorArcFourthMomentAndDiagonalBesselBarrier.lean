import GaloisForLFunctions.PrimeExponentialSums.PrimesOffMajorArcs
import GaloisForLFunctions.goldbach.CircleMethod.BandMatchedMinimalHalfGridAndEdgeSpike

/-!
# Bounded-Cardinality Major-Arc `η² (# P_N)³` Fourth-Moment Compression and the `(1 / 4) (log N)² Δ₀²` Fourth-Moment Bessel Barrier

On the lossless `4×`-compressed band-matched half-grid `R' = N - 1` (`R = 2 (N - 1)`), combining
`PrimeExponentialSums.exists_off_major_arcs` with bijective in-band Plancherel establishes both
constant-cardinality major-arc fourth-moment compression and an unconditional `(log N)²` lower
bound obstructing single-target fourth-moment Bessel domination:

1. **Unweighted minimal half-grid circle-method identity and Parseval
   (`unweightedDyadicGoldbach_eq_minimal_halfGrid_fourier`,
   `sum_norm_sq_unweightedDyadicPrimeGridSum_minimal_halfGrid`):**
   For `N ≥ 2`, `R' ≥ N - 1`, and `K ∈ Icc (N + 1) (2 N - 1)`, `unweightedDyadicGoldbachCount N (2 K)`
   equals `(1 / R') ∑_{r < R'} U_{2 R', N}(r)² ex(-K r / R')`, with unaliased half-grid Parseval
   `(1 / R') ∑_{r < R'} ‖U_{2 R', N}(r)‖² = #P_N` down to `N ≤ 2 R'`.

2. **Constant-cardinality major-arc fourth-moment compression
   (`exists_bounded_majorArc_inBand_fourth_moment_le`):**
   For every `η ∈ (0, 1]`, there exists a constant `C_maj : ℕ` (independent of `N`) such that
   eventually for all `N : ℕ`, a major-arc predicate `M_N` capturing at most `C_maj` points of
   `range (N - 1)` compresses the in-band Goldbach fourth-moment discrepancy to
   `∑_{K ∈ Icc (N + 1) (2 N - 1)} ‖G_N^unw(2 K) - A_{M_N}^unw(K)‖² ≤ η² (#P_N)³`.

3. **Irreducible `(1 / 4) ((N - 1) / #P_N)² Δ₀² ≍ (log N)² Δ₀²` fourth-moment Bessel barrier
   (`inBand_minorArc_fourth_moment_ge_quarter_logSq_sq`,
   `fourth_moment_bessel_exceeds_mainTerm_sq_by_log_ratio`):**
   For every `N ≥ 3` and every major-arc predicate `P` capturing at most half of the minimal
   half-grid `L²` Parseval energy, the in-band minor-arc fourth-moment sum is bounded below by
   `(1 / 4) (∑_{p ∈ P_N} (log p)²)² ≥ (1 / 4) ((N - 1) / #P_N)² ((∑_{p ∈ P_N} log p)² / (N - 1))²`,
   growing as `(1 / 4) (log N)² Δ₀² → ∞` and ruling out single-target fourth-moment Bessel control.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex Filter
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Unweighted Minimal Half-Grid Circle Method and Generic In-Band Plancherel -/

/-- Unweighted dyadic prime exponential sum `∑_{N < p ≤ 2 N, p prime} ex(p r / R)`. -/
def unweightedDyadicPrimeGridSum (R N r : ℕ) : ℂ :=
  ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, ex ((p : ℝ) * (r : ℝ) / (R : ℝ))

/-- Unweighted dyadic Goldbach pair count `#{(p₁, p₂) ∈ P_N × P_N : p₁ + p₂ = M}`. -/
def unweightedDyadicGoldbachCount (N M : ℕ) : ℕ :=
  ((((Ioc N (2 * N)).filter Nat.Prime) ×ˢ ((Ioc N (2 * N)).filter Nat.Prime)).filter
    (fun pq => pq.1 + pq.2 = M)).card

/-- Unweighted half-grid major-arc Fourier slice on `range R'`. -/
def unweightedHalfGridMajorFourier (R' N : ℕ) (P : ℕ → Prop) (K : ℕ) : ℂ :=
  (1 / (R' : ℂ)) *
    ∑ r ∈ (range R').filter P,
      (unweightedDyadicPrimeGridSum (2 * R') N r) ^ 2 *
        ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))

private lemma dyadic_prime_odd_and_bounds {N p : ℕ} (hN : 2 ≤ N)
    (hp : p ∈ (Ioc N (2 * N)).filter Nat.Prime) :
    p % 2 = 1 ∧ N + 1 ≤ p ∧ p ≤ 2 * N - 1 := by
  obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hmem
  have hp_gt2 : 2 < p := lt_of_le_of_lt hN hlo
  have hodd : p % 2 = 1 := by
    by_contra hmod
    have hdvd : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases (Nat.dvd_prime hpr).mp hdvd with h1 | h2 <;> omega
  have hne_2N : p ≠ 2 * N := by
    intro heq
    rw [heq] at hodd
    omega
  exact ⟨hodd, by omega, by omega⟩

/-- **Lossless unweighted minimal half-grid Fourier identity (`R' ≥ N - 1`):**
for every `N ≥ 2`, `R' > 0` with `N - 1 ≤ R'`, and `K ∈ Icc (N + 1) (2 * N - 1)`,
`unweightedDyadicGoldbachCount N (2 * K)` equals the `R'`-point unweighted half-grid Fourier sum. -/
theorem unweightedDyadicGoldbach_eq_minimal_halfGrid_fourier {R' N K : ℕ}
    (hN : 2 ≤ N) (hR'0 : 0 < R') (hNR' : N - 1 ≤ R')
    (hK : K ∈ Icc (N + 1) (2 * N - 1)) :
    (unweightedDyadicGoldbachCount N (2 * K) : ℂ) =
      (1 / (R' : ℂ)) *
        ∑ r ∈ range R',
          (unweightedDyadicPrimeGridSum (2 * R') N r) ^ 2 *
            ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'0.ne'
  obtain ⟨hK_lo, hK_hi⟩ := mem_Icc.mp hK
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hexpand : ∀ r : ℕ,
      (unweightedDyadicPrimeGridSum (2 * R') N r) ^ 2 *
          ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ex ((((p₁ + p₂ : ℕ) / 2 : ℕ) - (K : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ)) := by
    intro r
    unfold unweightedDyadicPrimeGridSum
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun p₁ hp₁ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p₂ hp₂ => ?_
    obtain ⟨ho1, _, _⟩ := dyadic_prime_odd_and_bounds hN hp₁
    obtain ⟨ho2, _, _⟩ := dyadic_prime_odd_and_bounds hN hp₂
    have h2J : 2 * ((p₁ + p₂) / 2) = p₁ + p₂ := by omega
    have h2Jr : 2 * (((p₁ + p₂) / 2 : ℕ) : ℝ) = (p₁ : ℝ) + (p₂ : ℝ) := by exact_mod_cast h2J
    rw [← ex_add, ← ex_add]
    congr 1
    push_cast
    have hEq :
        (p₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) +
          (p₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) +
          -((K : ℝ) * (r : ℝ) / (R' : ℝ)) =
        ((((p₁ + p₂) / 2 : ℕ) : ℝ) - (K : ℝ)) * (r : ℝ) / (R' : ℝ) := by
      push_cast
      field_simp [hR'r]
      linarith only [h2Jr]
    exact hEq.trans (by ring)
  simp_rw [hexpand]
  rw [sum_comm]
  have hcomm2 :
      (∑ p₁ ∈ P, ∑ r ∈ range R', ∑ p₂ ∈ P,
          ex ((((p₁ + p₂ : ℕ) / 2 : ℕ) - (K : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ))) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ r ∈ range R',
          ex ((((p₁ + p₂ : ℕ) / 2 : ℕ) - (K : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ)) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hcomm2]
  have horth : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      (∑ r ∈ range R',
          ex ((((p₁ + p₂ : ℕ) / 2 : ℕ) - (K : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ))) =
        if p₁ + p₂ = 2 * K then (R' : ℂ) else 0 := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨ho1, hlo1, hhi1⟩ := dyadic_prime_odd_and_bounds hN hp₁
    obtain ⟨ho2, hlo2, hhi2⟩ := dyadic_prime_odd_and_bounds hN hp₂
    let J : ℕ := (p₁ + p₂) / 2
    have h2J : 2 * J = p₁ + p₂ := by dsimp only [J]; omega
    have hJ_lo : N + 1 ≤ J := by omega
    have hJ_hi : J ≤ 2 * N - 1 := by omega
    have habs : |((J : ℤ) - (K : ℤ))| < (R' : ℤ) :=
      abs_lt.mpr ⟨by omega, by omega⟩
    have hsum := sum_ex_mul_div (R := R') hR'0 (d := (J : ℤ) - (K : ℤ)) habs
    change (∑ r ∈ range R', ex (((J : ℤ) - (K : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ))) = _
    rw [hsum]
    by_cases heq : p₁ + p₂ = 2 * K
    · have hJK : (J : ℤ) - (K : ℤ) = 0 := by omega
      rw [if_pos hJK, if_pos heq]
    · have hJK : (J : ℤ) - (K : ℤ) ≠ 0 := by omega
      rw [if_neg hJK, if_neg heq]
  have hsum_orth :
      (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ r ∈ range R',
          ex ((((p₁ + p₂ : ℕ) / 2 : ℕ) - (K : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ))) =
        (R' : ℂ) * ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if p₁ + p₂ = 2 * K then (1 : ℂ) else 0) := by
    calc
      _ = ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if p₁ + p₂ = 2 * K then (R' : ℂ) else 0) :=
            sum_congr rfl fun p₁ hp₁ => sum_congr rfl fun p₂ hp₂ => horth p₁ hp₁ p₂ hp₂
      _ = (R' : ℂ) * ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if p₁ + p₂ = 2 * K then (1 : ℂ) else 0) := by
            rw [mul_sum]
            refine sum_congr rfl fun p₁ _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun p₂ _ => ?_
            split_ifs <;> ring
  rw [hsum_orth, ← mul_assoc, one_div_mul_cancel hR'c, one_mul, ← sum_product', ← sum_filter]
  unfold unweightedDyadicGoldbachCount
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- **Unweighted minimal half-grid Parseval (`N ≤ 2 R'`):**
`(1 / R') ∑_{r < R'} ‖unweightedDyadicPrimeGridSum (2 * R') N r‖² = #P_N`. -/
theorem sum_norm_sq_unweightedDyadicPrimeGridSum_minimal_halfGrid {R' N : ℕ}
    (hN : 2 ≤ N) (hR'0 : 0 < R') (hNR' : N ≤ 2 * R') :
    (1 / (R' : ℝ)) * ∑ r ∈ range R', ‖unweightedDyadicPrimeGridSum (2 * R') N r‖ ^ 2 =
      (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := by
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'0.ne'
  let P := (Ioc N (2 * N)).filter Nat.Prime
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ r : ℕ,
      (‖unweightedDyadicPrimeGridSum (2 * R') N r‖ : ℂ) ^ 2 =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ex ((((p₁ / 2 : ℕ) : ℤ) - ((p₂ / 2 : ℕ) : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ)) := by
    intro r
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold unweightedDyadicPrimeGridSum
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun p₁ hp₁ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p₂ hp₂ => ?_
    rw [conj_ex, ← ex_add]
    obtain ⟨ho1, _, _⟩ := dyadic_prime_odd_and_bounds hN hp₁
    obtain ⟨ho2, _, _⟩ := dyadic_prime_odd_and_bounds hN hp₂
    have hm1 : (p₁ : ℝ) = 2 * ((p₁ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show p₁ = 2 * (p₁ / 2) + 1 by omega)
    have hm2 : (p₂ : ℝ) = 2 * ((p₂ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show p₂ = 2 * (p₂ / 2) + 1 by omega)
    congr 1
    rw [hm1, hm2]
    push_cast
    field_simp [hR'r]
    ring
  simp_rw [hterm]
  rw [sum_comm]
  have hcomm2 :
      (∑ p₁ ∈ P, ∑ r ∈ range R', ∑ p₂ ∈ P,
          ex ((((p₁ / 2 : ℕ) : ℤ) - ((p₂ / 2 : ℕ) : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ))) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ r ∈ range R',
          ex ((((p₁ / 2 : ℕ) : ℤ) - ((p₂ / 2 : ℕ) : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ)) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hcomm2]
  have horth : ∀ p₁ ∈ P,
      (∑ p₂ ∈ P, ∑ r ∈ range R',
          ex ((((p₁ / 2 : ℕ) : ℤ) - ((p₂ / 2 : ℕ) : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ))) =
        (R' : ℂ) := by
    intro p₁ hp₁
    obtain ⟨ho1, hlo1, hhi1⟩ := dyadic_prime_odd_and_bounds hN hp₁
    have hrow : ∀ p₂ ∈ P,
        (∑ r ∈ range R',
            ex ((((p₁ / 2 : ℕ) : ℤ) - ((p₂ / 2 : ℕ) : ℤ) : ℤ) * (r : ℝ) / (R' : ℝ))) =
          if p₂ = p₁ then (R' : ℂ) else 0 := by
      intro p₂ hp₂
      obtain ⟨ho2, hlo2, hhi2⟩ := dyadic_prime_odd_and_bounds hN hp₂
      have habs : |(((p₁ / 2 : ℕ) : ℤ) - ((p₂ / 2 : ℕ) : ℤ))| < (R' : ℤ) :=
        abs_lt.mpr ⟨by omega, by omega⟩
      rw [sum_ex_mul_div (R := R') hR'0 habs]
      by_cases heq : p₂ = p₁
      · subst heq; simp
      · have hne : (((p₁ / 2 : ℕ) : ℤ) - ((p₂ / 2 : ℕ) : ℤ)) ≠ 0 := by omega
        rw [if_neg hne, if_neg heq]
    rw [sum_congr rfl hrow, sum_ite_eq' P p₁, if_pos hp₁]
  rw [sum_congr rfl fun p₁ hp₁ => horth p₁ hp₁, sum_const, nsmul_eq_mul]
  field_simp [hR'c]

/-- Generic bijective in-band Plancherel identity across `K ∈ Icc (N + 1) (2 * N - 1)` on `range (N - 1)`. -/
private lemma sum_inBand_fourier_norm_sq_eq {N : ℕ} (hN : 3 ≤ N) (F : ℕ → ℂ) :
    ∑ K ∈ Icc (N + 1) (2 * N - 1),
        ‖(1 / ((N - 1 : ℕ) : ℂ)) *
          ∑ r ∈ range (N - 1),
            F r * ex (-((K : ℝ) * (r : ℝ) / ((N - 1 : ℕ) : ℝ)))‖ ^ 2 =
      (1 / ((N - 1 : ℕ) : ℝ)) * ∑ r ∈ range (N - 1), ‖F r‖ ^ 2 := by
  let R' : ℕ := N - 1
  have hR'0 : 0 < R' := by dsimp only [R']; omega
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  change ∑ K ∈ Icc (N + 1) (2 * N - 1),
      ‖(1 / (R' : ℂ)) * ∑ r ∈ range R', F r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 2 =
    (1 / (R' : ℝ)) * ∑ r ∈ range R', ‖F r‖ ^ 2
  have hbij :
      ∑ K ∈ Icc (N + 1) (2 * N - 1),
          ‖(1 / (R' : ℂ)) * ∑ r ∈ range R', F r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 2 =
        ∑ u ∈ range R',
          ‖(1 / (R' : ℂ)) *
            ∑ r ∈ range R', F r * ex (-(((N + 1 + u : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 2 := by
    refine sum_bij' (fun K _ => K - (N + 1)) (fun u _ => N + 1 + u)
      (fun K hK => ?_) (fun u hu => ?_) (fun K hK => ?_) (fun _ _ => by omega) (fun K hK => ?_)
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hK; rw [mem_range]; dsimp only [R']; omega
    · have hu_lt := mem_range.mp hu; rw [mem_Icc]; dsimp only [R'] at hu_lt; omega
    · obtain ⟨h1, _⟩ := mem_Icc.mp hK; omega
    · obtain ⟨h1, _⟩ := mem_Icc.mp hK
      rw [show N + 1 + (K - (N + 1)) = K by omega]
  rw [hbij]
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ u ∈ range R',
      (‖(1 / (R' : ℂ)) *
          ∑ r ∈ range R', F r * ex (-(((N + 1 + u : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ)))‖ : ℂ) ^ 2 =
        ((1 / (R' : ℂ)) ^ 2) *
          ∑ r₁ ∈ range R', ∑ r₂ ∈ range R',
            (F r₁ * (starRingEnd ℂ) (F r₂) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ)) := by
    intro u _
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
    have hpull :
        ((1 / (R' : ℂ)) *
            ∑ r₁ ∈ range R', F r₁ * ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ)))) *
          ((1 / (R' : ℂ)) *
            ∑ r₂ ∈ range R',
              (starRingEnd ℂ) (F r₂ * ex (-(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ))))) =
        ((1 / (R' : ℂ)) ^ 2) *
          ((∑ r₁ ∈ range R', F r₁ * ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ)))) *
            (∑ r₂ ∈ range R',
              (starRingEnd ℂ) (F r₂ * ex (-(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ)))))) := by
      ring
    rw [hpull, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_
    rw [map_mul, conj_ex]
    have hph :
        ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ))) *
            ex (- -(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ))) =
          ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ)) := by
      rw [← ex_add, ← ex_add]
      congr 1; push_cast; ring
    calc
      F r₁ * ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ))) *
          ((starRingEnd ℂ) (F r₂) * ex (- -(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ))))
          = (F r₁ * (starRingEnd ℂ) (F r₂)) *
              (ex (-(((N + 1 + u : ℕ) : ℝ) * (r₁ : ℝ) / (R' : ℝ))) *
                ex (- -(((N + 1 + u : ℕ) : ℝ) * (r₂ : ℝ) / (R' : ℝ)))) := by ring
      _ = _ := by rw [hph]; ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
  have hcomm2 :
      (∑ r₁ ∈ range R', ∑ u ∈ range R', ∑ r₂ ∈ range R',
          (F r₁ * (starRingEnd ℂ) (F r₂) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ))) =
        ∑ r₁ ∈ range R', ∑ r₂ ∈ range R', ∑ u ∈ range R',
          (F r₁ * (starRingEnd ℂ) (F r₂) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ)) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hcomm2]
  have horth : ∀ r₁ ∈ range R',
      (∑ r₂ ∈ range R', ∑ u ∈ range R',
          (F r₁ * (starRingEnd ℂ) (F r₂) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
            ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ))) =
        (R' : ℂ) * (((‖F r₁‖ ^ 2 : ℝ)) : ℂ) := by
    intro r₁ hr₁
    have hr1_lt := mem_range.mp hr₁
    have hrow : ∀ r₂ ∈ range R',
        (∑ u ∈ range R',
            (F r₁ * (starRingEnd ℂ) (F r₂) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ))) *
              ex ((((r₂ : ℤ) - (r₁ : ℤ) : ℤ) : ℝ) * (u : ℝ) / (R' : ℝ))) =
          if r₂ = r₁ then (R' : ℂ) * (((‖F r₁‖ ^ 2 : ℝ)) : ℂ) else 0 := by
      intro r₂ hr₂
      have hr2_lt := mem_range.mp hr₂
      rw [← mul_sum]
      have hsum_ex := sum_ex_mul_div (R := R') hR'0 (d := (r₂ : ℤ) - (r₁ : ℤ))
        (abs_lt.mpr ⟨by omega, by omega⟩)
      by_cases heq : r₂ = r₁
      · subst heq
        rw [if_pos (sub_self _)] at hsum_ex
        rw [hsum_ex, if_pos rfl]
        have hex0 : ex ((((r₂ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) = 1 := by
          have hz : ((((r₂ : ℤ) - (r₂ : ℤ) : ℤ) : ℝ) * ((N + 1 : ℕ) : ℝ) / (R' : ℝ)) = 0 := by
            push_cast; ring
          rw [hz, ex_zero]
        rw [hex0, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      · have hzne : (r₂ : ℤ) - (r₁ : ℤ) ≠ 0 := by omega
        rw [if_neg hzne] at hsum_ex
        rw [hsum_ex, if_neg heq, mul_zero]
    rw [sum_congr rfl hrow, sum_ite_eq' (range R') r₁, if_pos hr₁]
  rw [sum_congr rfl horth, ← mul_sum]
  field_simp [hR'c]
  push_cast
  rfl

/-! ## §2. Constant-Cardinality Major-Arc `η² (# P_N)³` Fourth-Moment Compression -/

/-- **Unconditional constant-cardinality major-arc fourth-moment compression:**
for every `η ∈ (0, 1]`, there exists `C_maj : ℕ` (independent of `N`) such that eventually for all
`N : ℕ`, a major-arc predicate `M_N` on `range (N - 1)` of cardinality `≤ C_maj` compresses the
in-band unweighted Goldbach fourth-moment discrepancy to at most `η² (# P_N)³`. -/
theorem exists_bounded_majorArc_inBand_fourth_moment_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C_maj : ℕ, ∀ᶠ N : ℕ in atTop, ∃ M_N : ℕ → Prop,
      ((range (N - 1)).filter M_N).card ≤ C_maj ∧
      ∑ K ∈ Icc (N + 1) (2 * N - 1),
          ‖(unweightedDyadicGoldbachCount N (2 * K) : ℂ) -
            unweightedHalfGridMajorFourier (N - 1) N M_N K‖ ^ 2 ≤
        η ^ 2 * (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) ^ 3 := by
  obtain ⟨Q₀, W, _hW0, hoff⟩ := exists_off_major_arcs hη hη1
  set W_nat : ℕ := ⌈W⌉₊
  set C_maj : ℕ := Q₀ * (3 * Q₀ + 1) * (4 * W_nat + 1)
  refine ⟨C_maj, ?_⟩
  filter_upwards [hoff, eventually_ge_atTop (max 4 (W_nat + 3))] with N hN_off hN_ge
  have hN4 : 4 ≤ N := (le_max_left 4 (W_nat + 3)).trans hN_ge
  have hNW : W_nat + 3 ≤ N := (le_max_right 4 (W_nat + 3)).trans hN_ge
  have hWN : W ≤ (N : ℝ) := (Nat.le_ceil W).trans (by exact_mod_cast (show W_nat ≤ N by omega))
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hR'0 : 0 < N - 1 := by omega
  set M_N : ℕ → Prop := fun r =>
    ∃ q ∈ Icc 1 Q₀, ∃ a : ℤ, |(r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)| ≤ W / (N : ℝ)
  refine ⟨M_N, ?_, ?_⟩
  · -- Cardinality bound `((range (N - 1)).filter M_N).card ≤ C_maj`.
    let Aset : Finset ℤ := Icc (-(Q₀ : ℤ)) (2 * (Q₀ : ℤ))
    let NatBox : ℕ × ℤ → Finset ℕ := fun qa =>
      let c : ℝ := ((2 * (N - 1) : ℕ) : ℝ) * (qa.2 : ℝ) / (qa.1 : ℝ)
      Icc (⌊c - 2 * (W_nat : ℝ)⌋₊) (⌊c + 2 * (W_nat : ℝ)⌋₊)
    have hsub_boxes :
        (range (N - 1)).filter M_N ⊆ ((Icc 1 Q₀) ×ˢ Aset).biUnion NatBox := by
      intro r hr
      obtain ⟨hr_range, q, hq_icc, a, hdist⟩ := mem_filter.mp hr
      have hr_lt : r < N - 1 := mem_range.mp hr_range
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq_icc
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have h2R'_pos : (0 : ℝ) < ((2 * (N - 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * (N - 1) by omega)
      have hWN1 : W / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr hWN
      have hrat_lo : 0 ≤ (r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ) := by positivity
      have hrat_hi : (r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2R'_pos (by norm_num)]
        have hr_le : (r : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hr_lt.le
        push_cast at hr_le ⊢
        linarith
      obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
      have ha_mem : a ∈ Aset := by
        have haq_lo : -(1 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by linarith
        have haq_hi : (a : ℝ) / (q : ℝ) ≤ 2 := by linarith
        rw [le_div_iff₀ hq0] at haq_lo
        rw [div_le_iff₀ hq0] at haq_hi
        have hqQ_r : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hqQ
        have ha_lo : -((Q₀ : ℤ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
        have ha_hi : (a : ℝ) ≤ ((2 * (Q₀ : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact mem_Icc.mpr ⟨by exact_mod_cast ha_lo, by exact_mod_cast ha_hi⟩
      rw [mem_biUnion]
      refine ⟨(q, a), mem_product.mpr ⟨hq_icc, ha_mem⟩, ?_⟩
      dsimp only [NatBox]
      set c : ℝ := ((2 * (N - 1) : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)
      have hrc_abs : |(r : ℝ) - c| ≤ 2 * (W_nat : ℝ) := by
        have heq_rc :
            (r : ℝ) - c =
              ((2 * (N - 1) : ℕ) : ℝ) * ((r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)) := by
          dsimp only [c]
          field_simp [h2R'_pos.ne', hq0.ne']
        rw [heq_rc, abs_mul, abs_of_pos h2R'_pos]
        have h2R'_le : ((2 * (N - 1) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
          exact_mod_cast (show 2 * (N - 1) ≤ 2 * N by omega)
        have hWW : W ≤ (W_nat : ℝ) := Nat.le_ceil W
        calc
          ((2 * (N - 1) : ℕ) : ℝ) * |(r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)|
              ≤ (2 * (N : ℝ)) * (W / (N : ℝ)) :=
                mul_le_mul h2R'_le hdist (abs_nonneg _) (by positivity)
          _ = 2 * W := by field_simp [hN0.ne']
          _ ≤ 2 * (W_nat : ℝ) := by linarith
      obtain ⟨hrc1, hrc2⟩ := abs_le.mp hrc_abs
      rw [mem_Icc]
      refine ⟨?_, ?_⟩
      · by_cases hpos_lo : 0 ≤ c - 2 * (W_nat : ℝ)
        · have hfl : (⌊c - 2 * (W_nat : ℝ)⌋₊ : ℝ) ≤ c - 2 * (W_nat : ℝ) := Nat.floor_le hpos_lo
          have hle_r : (⌊c - 2 * (W_nat : ℝ)⌋₊ : ℝ) ≤ (r : ℝ) := by linarith
          exact_mod_cast hle_r
        · rw [Nat.floor_eq_zero.mpr (by linarith)]
          exact Nat.zero_le r
      · exact Nat.le_floor (by linarith)
    have hbox_card : ∀ qa ∈ (Icc 1 Q₀) ×ˢ Aset, (NatBox qa).card ≤ 4 * W_nat + 1 := by
      intro qa _
      dsimp only [NatBox]
      set c : ℝ := ((2 * (N - 1) : ℕ) : ℝ) * (qa.2 : ℝ) / (qa.1 : ℝ)
      rw [Nat.card_Icc]
      by_cases hhi_pos : 0 ≤ c + 2 * (W_nat : ℝ)
      · have hhi_le : (⌊c + 2 * (W_nat : ℝ)⌋₊ : ℝ) ≤ c + 2 * (W_nat : ℝ) := Nat.floor_le hhi_pos
        have hlo_gt : c - 2 * (W_nat : ℝ) - 1 < (⌊c - 2 * (W_nat : ℝ)⌋₊ : ℝ) :=
          sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
        have hdiff_lt :
            (⌊c + 2 * (W_nat : ℝ)⌋₊ : ℝ) <
              (⌊c - 2 * (W_nat : ℝ)⌋₊ : ℝ) + (4 * (W_nat : ℝ) + 1) := by
          linarith
        have hdiff_nat :
            ⌊c + 2 * (W_nat : ℝ)⌋₊ < ⌊c - 2 * (W_nat : ℝ)⌋₊ + (4 * W_nat + 1) := by
          exact_mod_cast hdiff_lt
        omega
      · rw [Nat.floor_eq_zero.mpr (by linarith)]
        omega
    have hA_card : Aset.card = 3 * Q₀ + 1 := by
      dsimp only [Aset]
      rw [Int.card_Icc]
      omega
    have hQ_card : (Icc 1 Q₀).card = Q₀ := by
      rw [Nat.card_Icc]; omega
    calc
      ((range (N - 1)).filter M_N).card
          ≤ (((Icc 1 Q₀) ×ˢ Aset).biUnion NatBox).card := card_le_card hsub_boxes
      _ ≤ ∑ qa ∈ (Icc 1 Q₀) ×ˢ Aset, (NatBox qa).card := card_biUnion_le
      _ ≤ ∑ _qa ∈ (Icc 1 Q₀) ×ˢ Aset, (4 * W_nat + 1) := sum_le_sum hbox_card
      _ = ((Icc 1 Q₀) ×ˢ Aset).card * (4 * W_nat + 1) := Finset.sum_const_nat (fun _ _ => rfl)
      _ = C_maj := by rw [card_product, hQ_card, hA_card]
  · -- Fourth-moment bound via `sum_inBand_fourier_norm_sq_eq` + `hN_off` + unweighted Parseval.
    let F : ℕ → ℂ := fun r =>
      if ¬ M_N r then (unweightedDyadicPrimeGridSum (2 * (N - 1)) N r) ^ 2 else 0
    have hdiff_eq : ∀ K ∈ Icc (N + 1) (2 * N - 1),
        (unweightedDyadicGoldbachCount N (2 * K) : ℂ) -
            unweightedHalfGridMajorFourier (N - 1) N M_N K =
          (1 / ((N - 1 : ℕ) : ℂ)) *
            ∑ r ∈ range (N - 1),
              F r * ex (-((K : ℝ) * (r : ℝ) / ((N - 1 : ℕ) : ℝ))) := by
      intro K hK
      rw [unweightedDyadicGoldbach_eq_minimal_halfGrid_fourier (R' := N - 1) (by omega) hR'0 le_rfl hK]
      unfold unweightedHalfGridMajorFourier
      rw [← mul_sub]
      congr 1
      have hsp := (sum_filter_add_sum_filter_not (range (N - 1)) M_N
        (fun r => (unweightedDyadicPrimeGridSum (2 * (N - 1)) N r) ^ 2 *
          ex (-((K : ℝ) * (r : ℝ) / ((N - 1 : ℕ) : ℝ))))).symm
      have hminor_eq :
          ∑ r ∈ (range (N - 1)).filter (fun r => ¬ M_N r),
              (unweightedDyadicPrimeGridSum (2 * (N - 1)) N r) ^ 2 *
                ex (-((K : ℝ) * (r : ℝ) / ((N - 1 : ℕ) : ℝ))) =
            ∑ r ∈ range (N - 1),
              F r * ex (-((K : ℝ) * (r : ℝ) / ((N - 1 : ℕ) : ℝ))) := by
        rw [sum_filter]
        refine sum_congr rfl fun r _ => ?_
        dsimp only [F]
        split_ifs <;> ring
      rw [hsp, add_sub_cancel_left, hminor_eq]
    have hcong_K :
        ∑ K ∈ Icc (N + 1) (2 * N - 1),
            ‖(unweightedDyadicGoldbachCount N (2 * K) : ℂ) -
              unweightedHalfGridMajorFourier (N - 1) N M_N K‖ ^ 2 =
          ∑ K ∈ Icc (N + 1) (2 * N - 1),
            ‖(1 / ((N - 1 : ℕ) : ℂ)) *
              ∑ r ∈ range (N - 1),
                F r * ex (-((K : ℝ) * (r : ℝ) / ((N - 1 : ℕ) : ℝ)))‖ ^ 2 :=
      sum_congr rfl fun K hK => by rw [hdiff_eq K hK]
    rw [hcong_K, sum_inBand_fourier_norm_sq_eq (by omega) F]
    set cardP : ℝ := (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ)
    have hF_le : ∀ r ∈ range (N - 1),
        ‖F r‖ ^ 2 ≤ (η * cardP) ^ 2 * ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 := by
      intro r _
      dsimp only [F]
      by_cases hmr : ¬ M_N r
      · rw [if_pos hmr, norm_pow]
        have hoff_r :
            ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ≤ η * cardP := by
          have hfar : ∀ q ∈ Icc 1 Q₀, ∀ a : ℤ,
              W / (N : ℝ) < |(r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)| := by
            intro q hq a
            by_contra hle
            push Not at hle
            exact hmr ⟨q, hq, a, hle⟩
          have hb := hN_off ((r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ)) hfar
          have hsum_eq :
              unweightedDyadicPrimeGridSum (2 * (N - 1)) N r =
                ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
                  ex ((p : ℝ) * ((r : ℝ) / ((2 * (N - 1) : ℕ) : ℝ))) := by
            unfold unweightedDyadicPrimeGridSum
            refine sum_congr rfl fun p _ => ?_
            rw [mul_div_assoc]
          rwa [← hsum_eq] at hb
        have hsq_off :
            ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 ≤ (η * cardP) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hoff_r 2
        calc
          (‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2) ^ 2
              = ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 *
                  ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 := sq _
          _ ≤ (η * cardP) ^ 2 * ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_off (sq_nonneg _)
      · rw [if_neg hmr, norm_zero, zero_pow two_ne_zero]
        positivity
    have hpars :=
      sum_norm_sq_unweightedDyadicPrimeGridSum_minimal_halfGrid (R' := N - 1) (by omega) hR'0 (by omega)
    calc
      (1 / ((N - 1 : ℕ) : ℝ)) * ∑ r ∈ range (N - 1), ‖F r‖ ^ 2
          ≤ (1 / ((N - 1 : ℕ) : ℝ)) *
              ∑ r ∈ range (N - 1),
                (η * cardP) ^ 2 * ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum hF_le) (by positivity)
      _ = (η * cardP) ^ 2 *
            ((1 / ((N - 1 : ℕ) : ℝ)) *
              ∑ r ∈ range (N - 1), ‖unweightedDyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2) := by
            rw [← mul_sum]; ring
      _ = (η * cardP) ^ 2 * cardP := by rw [hpars]
      _ = η ^ 2 * cardP ^ 3 := by ring

/-! ## §3. Irreducible `(1 / 4) ((N - 1) / #P_N)² Δ₀²` Fourth-Moment Bessel Barrier -/

private lemma sq_sum_le_card_mul_sum_sq_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
        2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hpt : ∀ i ∈ s,
        (∑ j ∈ s, (f i - f j) ^ 2) =
          (s.card : ℝ) * f i ^ 2 + (∑ j ∈ s, f j ^ 2) - 2 * f i * (∑ j ∈ s, f j) := by
      intro i _
      have hv : ∀ j ∈ s, (f i - f j) ^ 2 = (f i ^ 2 + f j ^ 2) - (2 * f i) * f j :=
        fun _ _ => by ring
      rw [sum_congr rfl hv, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hpull : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have h1 : ∀ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = (2 * ∑ j ∈ s, f j) * f i :=
        fun _ _ => by ring
      rw [sum_congr rfl h1, ← mul_sum, sq]
      ring
    rw [hpull]
    ring
  linarith

/-- **Quarter-diagonal fourth-moment floor on the `4×`-compressed half-grid (`N ≥ 3`):**
for every major-arc predicate `P` capturing at most half of the minimal half-grid `L²` Parseval
energy, the in-band minor-arc fourth-moment Parseval sum is bounded below by
`(1 / 4) (∑_{N < p ≤ 2 N} (log p)²)²`. -/
theorem inBand_minorArc_fourth_moment_ge_quarter_logSq_sq {N : ℕ} (hN : 3 ≤ N)
    (P : ℕ → Prop) [DecidablePred P]
    (hhalf :
      ∑ r ∈ (range (N - 1)).filter P, ‖dyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 ≤
        (1 / 2) * ((N - 1 : ℕ) : ℝ) *
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) :
    (1 / 4) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) ^ 2 ≤
      ∑ K ∈ Icc (N + 1) (2 * N - 1),
        ‖bandHalfGridMinorArcFourier (N - 1) N (fun r => ¬ P r) K‖ ^ 2 := by
  let R' : ℕ := N - 1
  have hR'0 : 0 < R' := by dsimp only [R']; omega
  have hR'r_pos : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  let F : ℕ → ℂ := fun r =>
    if ¬ P r then (dyadicPrimeGridSum (2 * R') N r) ^ 2 else 0
  have hslice_eq : ∀ K : ℕ,
      bandHalfGridMinorArcFourier R' N (fun r => ¬ P r) K =
        (1 / (R' : ℂ)) *
          ∑ r ∈ range R', F r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    intro K
    unfold bandHalfGridMinorArcFourier
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [F]
    split_ifs <;> ring
  have hplanch :
      ∑ K ∈ Icc (N + 1) (2 * N - 1),
          ‖bandHalfGridMinorArcFourier R' N (fun r => ¬ P r) K‖ ^ 2 =
        (1 / (R' : ℝ)) *
          ∑ r ∈ (range R').filter (fun r => ¬ P r),
            ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
    simp_rw [hslice_eq]
    rw [sum_inBand_fourier_norm_sq_eq hN F]
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [F]
    by_cases hnr : ¬ P r
    · rw [if_pos hnr, norm_pow]; ring
    · rw [if_neg hnr, norm_zero, zero_pow two_ne_zero]
  change (1 / 4) * (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) ^ 2 ≤
    ∑ K ∈ Icc (N + 1) (2 * N - 1),
      ‖bandHalfGridMinorArcFourier R' N (fun r => ¬ P r) K‖ ^ 2
  rw [hplanch]
  set E₂ : ℝ := ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2
  have hE₂_nn : 0 ≤ E₂ := sum_nonneg fun _ _ => sq_nonneg _
  have hpars := sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid (R' := R') (by omega) hR'0 (by omega)
  have hpars_mul :
      ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 = (R' : ℝ) * E₂ := by
    have hm :
        (R' : ℝ) * ((1 / (R' : ℝ)) * ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2) =
          (R' : ℝ) * E₂ :=
      congrArg ((R' : ℝ) * ·) hpars
    rw [← mul_assoc, mul_one_div_cancel hR'r_pos.ne', one_mul] at hm
    exact hm
  have hsp := sum_filter_add_sum_filter_not (range R') P
    (fun r => ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2)
  have hminor_l2 :
      (1 / 2) * (R' : ℝ) * E₂ ≤
        ∑ r ∈ (range R').filter (fun r => ¬ P r), ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
    change ∑ r ∈ (range R').filter P, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 ≤
      (1 / 2) * (R' : ℝ) * E₂ at hhalf
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq_local ((range R').filter (fun r => ¬ P r))
    (fun r => ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2)
  have hcard_le : (((range R').filter (fun r => ¬ P r)).card : ℝ) ≤ (R' : ℝ) := by
    have hnat : ((range R').filter (fun r => ¬ P r)).card ≤ R' :=
      (card_le_card (filter_subset _ _)).trans (by rw [card_range])
    exact_mod_cast hnat
  have hsq_l4 :
      ((1 / 2) * (R' : ℝ) * E₂) ^ 2 ≤
        (R' : ℝ) * ∑ r ∈ (range R').filter (fun r => ¬ P r),
          ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
    calc
      ((1 / 2) * (R' : ℝ) * E₂) ^ 2
          ≤ (∑ r ∈ (range R').filter (fun r => ¬ P r),
              ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hminor_l2 2
      _ ≤ (((range R').filter (fun r => ¬ P r)).card : ℝ) *
            ∑ r ∈ (range R').filter (fun r => ¬ P r),
              (‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2) ^ 2 := hcs
      _ ≤ (R' : ℝ) *
            ∑ r ∈ (range R').filter (fun r => ¬ P r),
              ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
            refine mul_le_mul hcard_le ?_ (sum_nonneg fun _ _ => sq_nonneg _) hR'r_pos.le
            refine sum_le_sum fun r _ => ?_
            ring_nf; exact le_rfl
  rw [one_div, le_inv_mul_iff₀ hR'r_pos]
  have hdiv :
      (R' : ℝ) * ((1 / 4) * E₂ ^ 2) = ((1 / 2) * (R' : ℝ) * E₂) ^ 2 / (R' : ℝ) :=
    (eq_div_iff hR'r_pos.ne').mpr (by ring)
  rw [hdiv, div_le_iff₀ hR'r_pos]
  linarith

/-- **Exact `(1 / 4) ((N - 1) / #P_N)² Δ₀²` amplification over the squared Goldbach main term:**
whenever `P_N = (Ioc N (2 N)).filter Nat.Prime` is nonempty and `P` captures at most half of the
minimal half-grid `L²` Parseval energy, the in-band minor-arc fourth-moment Parseval sum exceeds
`Δ₀² = ((∑_{p ∈ P_N} log p)² / (N - 1))²` by at least `(1 / 4) ((N - 1) / #P_N)² ≍ (log N)²`. -/
theorem fourth_moment_bessel_exceeds_mainTerm_sq_by_log_ratio {N : ℕ} (hN : 3 ≤ N)
    (hne : ((Ioc N (2 * N)).filter Nat.Prime).Nonempty)
    (P : ℕ → Prop) [DecidablePred P]
    (hhalf :
      ∑ r ∈ (range (N - 1)).filter P, ‖dyadicPrimeGridSum (2 * (N - 1)) N r‖ ^ 2 ≤
        (1 / 2) * ((N - 1 : ℕ) : ℝ) *
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) :
    (1 / 4) *
        ((((N - 1 : ℕ) : ℝ) / ((((Ioc N (2 * N)).filter Nat.Prime).card : ℕ) : ℝ)) ^ 2) *
        (((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 /
          ((N - 1 : ℕ) : ℝ)) ^ 2) ≤
      ∑ K ∈ Icc (N + 1) (2 * N - 1),
        ‖bandHalfGridMinorArcFourier (N - 1) N (fun r => ¬ P r) K‖ ^ 2 := by
  refine le_trans ?_ (inBand_minorArc_fourth_moment_ge_quarter_logSq_sq hN P hhalf)
  set P_N := (Ioc N (2 * N)).filter Nat.Prime
  have hcard_pos : (0 : ℝ) < (P_N.card : ℝ) := by exact_mod_cast hne.card_pos
  have hR'_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have hcs := sq_sum_le_card_mul_sum_sq_local P_N (fun p => Real.log (p : ℝ))
  have hdiv_le :
      (∑ p ∈ P_N, Real.log (p : ℝ)) ^ 2 / (P_N.card : ℝ) ≤
        ∑ p ∈ P_N, (Real.log (p : ℝ)) ^ 2 := by
    rw [div_le_iff₀ hcard_pos, mul_comm]
    exact hcs
  have hsq_le :
      ((∑ p ∈ P_N, Real.log (p : ℝ)) ^ 2 / (P_N.card : ℝ)) ^ 2 ≤
        (∑ p ∈ P_N, (Real.log (p : ℝ)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv_le 2
  have halg :
      (1 / 4) *
          ((((N - 1 : ℕ) : ℝ) / (P_N.card : ℝ)) ^ 2) *
          (((∑ p ∈ P_N, Real.log (p : ℝ)) ^ 2 / ((N - 1 : ℕ) : ℝ)) ^ 2) =
        (1 / 4) * ((∑ p ∈ P_N, Real.log (p : ℝ)) ^ 2 / (P_N.card : ℝ)) ^ 2 := by
    field_simp [hcard_pos.ne', hR'_pos.ne']
  rw [halg]
  exact mul_le_mul_of_nonneg_left hsq_le (by norm_num)

#print axioms unweightedDyadicGoldbach_eq_minimal_halfGrid_fourier
#print axioms sum_norm_sq_unweightedDyadicPrimeGridSum_minimal_halfGrid
#print axioms exists_bounded_majorArc_inBand_fourth_moment_le
#print axioms inBand_minorArc_fourth_moment_ge_quarter_logSq_sq
#print axioms fourth_moment_bessel_exceeds_mainTerm_sq_by_log_ratio

end
end GaloisForLFunctions.Goldbach.CircleMethod
