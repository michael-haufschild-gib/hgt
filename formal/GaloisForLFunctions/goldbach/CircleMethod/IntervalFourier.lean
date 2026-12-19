import GaloisForLFunctions.goldbach.CircleMethod.GoldbachExceptionalSetEngine
import GaloisForLFunctions.RHTower.Sieve.DyadicMeanSquare

/-!
# Interval Fourier coefficients of the Goldbach convolution

Localize one summand to a variable interval and keep the complementary summand
on the full dyadic block. The complete rational models have coefficients given
by the truncated Ramanujan series. A mean square estimate proportional to
interval length then controls the maximum over both endpoints.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.Intervals

open Finset
open GaloisForLFunctions.LogarithmicChowla
open RHTower.Sieve
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- Integer interval transform at frequency `r/R`. -/
def grid (w : ℕ → ℂ) (R A B r : ℕ) : ℂ :=
  ∑ n ∈ Ioc A B, w n * ex ((n : ℝ) * r / R)

/-- Inverse transform, with the normalization on the frequency side. -/
def coeff (R M : ℕ) (f : ℕ → ℂ) : ℂ :=
  (1 / (R : ℂ)) * ∑ r ∈ range R, f r * ex (-((M : ℝ) * r / R))

/-- One summand constrained to `(A,B]`, the other to `(N,2N]`. -/
def pairGrid (w : ℕ → ℂ) (N A B r : ℕ) : ℂ :=
  grid w (5 * N) N (2 * N) r * grid w (5 * N) A B r

/-- The log-weight of a prime, extended by zero. -/
def prime (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

/-- Ramanujan amplitude of a reduced rational of denominator `q`. -/
def amplitude (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)

/-- The rational model at the center `a/q`, as a weight in the integer variable. -/
def model (c : ℕ × ℕ) (n : ℕ) : ℂ :=
  amplitude c.1 * ex (-((c.2 : ℝ) * n / c.1))

/-- Denominator cutoff for the major arcs. -/
def cutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊

/-- Difference of the prime product and all *complete* rational models. -/
def remainderGrid (N A B r : ℕ) : ℂ :=
  pairGrid prime N A B r - ∑ c ∈ fareyCenters (cutoff N), pairGrid (model c) N A B r

/-- Real error coefficient for an interval. -/
def discrepancy (N M A B : ℕ) : ℝ :=
  (coeff (5 * N) M (remainderGrid N A B)).re

/-- Truncation at the same denominator cutoff as the grid. -/
def truncated (N M : ℕ) : ℝ :=
  (∑ q ∈ Icc 1 (cutoff N), amplitude q ^ 2 * ramanujanSum q M).re

/-- The available first primes, determining the second prime uniquely. -/
def firstPrimes (M A B : ℕ) : Finset ℕ :=
  (Ioc A B).filter fun p => p.Prime ∧ (M - p).Prime

/-- Goldbach mass on an interval of first summands. -/
def mass (M A B : ℕ) : ℝ :=
  ∑ p ∈ firstPrimes M A B, Real.log p * Real.log ((M - p : ℕ) : ℝ)

theorem grid_prime (R N r : ℕ) :
    grid prime R N (2 * N) r = dyadicPrimeGridSum R N r := by
  simp only [grid, prime, dyadicPrimeGridSum, sum_filter, ite_mul, zero_mul]

theorem grid_add (w : ℕ → ℂ) (R r : ℕ) {A B C : ℕ} (hab : A ≤ B) (hbc : B ≤ C) :
    grid w R A B r + grid w R B C r = grid w R A C r := by
  unfold grid
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, sum_union (Ioc_disjoint_Ioc.mpr (by omega))]

theorem norm_grid_le {w : ℕ → ℂ} {R A B r : ℕ} {L : ℝ}
    (hw : ∀ n ∈ Ioc A B, ‖w n‖ ≤ L) : ‖grid w R A B r‖ ≤ (↑(B - A) : ℝ) * L := by
  calc
    _ ≤ ∑ _n ∈ Ioc A B, L := (norm_sum_le _ _).trans <| sum_le_sum fun n hn => by
      rw [norm_mul, norm_ex, mul_one]
      exact hw n hn
    _ = _ := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]

/-- Parseval keeps the length of the shorter factor. -/
theorem sum_sq_grid_le {w : ℕ → ℂ} {R A B : ℕ} (hb : B < R) {L : ℝ}
    (hw : ∀ n ∈ Ioc A B, ‖w n‖ ≤ L) :
    ∑ r ∈ range R, ‖grid w R A B r‖ ^ 2 ≤ (R : ℝ) * ((↑(B - A) : ℝ) * L ^ 2) := by
  let u : ℕ → ℂ := fun n => if A < n then w n else 0
  have hi : Ioc A B = (range (B + 1)).filter (A < ·) := by
    ext n
    simp only [mem_Ioc, mem_filter, mem_range]
    omega
  have hg (r : ℕ) : grid w R A B r =
      ∑ n ∈ range (B + 1), u n * ex ((n : ℝ) * r / R) := by
    simp only [grid, hi, sum_filter, u, ite_mul, zero_mul]
  have he : ∑ n ∈ range (B + 1), Complex.normSq (u n) =
      ∑ n ∈ Ioc A B, ‖w n‖ ^ 2 := by
    rw [hi, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : A < n <;> simp [u, hn, Complex.normSq_eq_norm_sq]
  simp only [hg, ← Complex.normSq_eq_norm_sq]
  rw [sum_normSq_eq (by omega : 0 < R) (show B + 1 ≤ R by omega), he]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R)
  calc
    _ ≤ ∑ _n ∈ Ioc A B, L ^ 2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hw n hn) 2
    _ = _ := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]

/-- Dual Parseval for the real part of the inverse transform. -/
theorem sum_sq_coeff_le {R : ℕ} (hr : 0 < R) (f : ℕ → ℂ) :
    (R : ℝ) * ∑ M ∈ range R, (coeff R M f).re ^ 2 ≤ ∑ r ∈ range R, ‖f r‖ ^ 2 := by
  have hr' : (0 : ℝ) < R := by exact_mod_cast hr
  let u := fun r => (starRingEnd ℂ) (f r)
  have he (M : ℕ) : ‖(R : ℂ) * coeff R M f‖ ^ 2 =
      Complex.normSq (∑ r ∈ range R, u r * ex ((r : ℝ) * M / R)) := by
    rw [coeff, ← mul_assoc, mul_one_div_cancel (by exact_mod_cast hr.ne' : (R : ℂ) ≠ 0),
      one_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_conj, map_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, conj_ex, neg_neg, mul_comm (M : ℝ)]
  have h := sum_normSq_eq hr le_rfl u
  simp only [u, Complex.normSq_conj] at h
  simp only [Complex.normSq_eq_norm_sq] at h
  apply le_of_mul_le_mul_left _ hr'
  rw [← mul_assoc, ← h, mul_sum]
  refine sum_le_sum fun M _ => ?_
  rw [← Complex.normSq_eq_norm_sq, ← he, norm_mul, mul_pow, Complex.norm_natCast, ← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- Orthogonality singles out the complementary integer without cyclic aliases. -/
private theorem single_coeff {N M p : ℕ} (hn : 0 < N) (hm : M < 5 * N)
    (hp : p ≤ 2 * N) (hc : M - p ∈ Ioc N (2 * N)) (w : ℕ → ℂ) :
    ∑ r ∈ range (5 * N), grid w (5 * N) N (2 * N) r *
        (w p * ex ((p : ℝ) * r / ((5 * N : ℕ) : ℝ))) *
          ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) =
      ((5 * N : ℕ) : ℂ) * (w p * w (M - p)) := by
  let R := 5 * N
  have hR : 0 < R := by unfold R; omega
  have cp := mem_Ioc.mp hc
  simp only [grid, sum_mul]
  rw [sum_comm]
  have term (n : ℕ) (h : n ∈ Ioc N (2 * N)) :
      ∑ r ∈ range R, w n * ex ((n : ℝ) * r / R) * (w p * ex ((p : ℝ) * r / R)) *
        ex (-((M : ℝ) * r / R)) =
      if M - p = n then (R : ℂ) * (w p * w (M - p)) else 0 := by
    let d : ℤ := (n : ℤ) + p - M
    have hd : |d| < (R : ℤ) := by
      have := (mem_Ioc.mp h).2
      rw [abs_lt]
      unfold d R
      omega
    have hph (r : ℕ) : ex ((n : ℝ) * r / R) * ex ((p : ℝ) * r / R) *
        ex (-((M : ℝ) * r / R)) = ex ((d : ℝ) * r / R) := by
      rw [← ex_add, ← ex_add]
      congr 1
      unfold d
      push_cast
      ring
    calc
      _ = ∑ r ∈ range R, (w p * w n) * ex ((d : ℝ) * r / R) := by
        refine sum_congr rfl fun r _ => ?_
        rw [← hph]
        ring
      _ = _ := by
        rw [← mul_sum, sum_ex_mul_div hR hd]
        have hd0 : d = 0 ↔ M - p = n := by unfold d; omega
        simp only [hd0]
        split_ifs with hpn
        · rw [hpn, mul_comm]
        · rw [mul_zero]
  rw [sum_congr rfl term, sum_ite_eq_of_mem _ _ _ hc]

theorem coeff_pairGrid {N M A B : ℕ} (hn : 0 < N) (hm : M < 5 * N)
    (hb : B ≤ 2 * N) (hc : ∀ p ∈ Ioc A B, M - p ∈ Ioc N (2 * N)) (w : ℕ → ℂ) :
    coeff (5 * N) M (pairGrid w N A B) = ∑ p ∈ Ioc A B, w p * w (M - p) := by
  have hr : ((5 * N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 5 * N ≠ 0 by omega)
  unfold coeff pairGrid
  conv_lhs =>
    rhs
    simp only [show ∀ r, grid w (5 * N) A B r =
      ∑ p ∈ Ioc A B, w p * ex ((p : ℝ) * r / ((5 * N : ℕ) : ℝ)) from fun _ => rfl,
      mul_sum, sum_mul]
  rw [sum_comm, sum_congr rfl (fun p hp =>
    single_coeff hn hm ((mem_Ioc.mp hp).2.trans hb) (hc p hp) w), ← mul_sum,
    ← mul_assoc, one_div, inv_mul_cancel₀ hr, one_mul]

private theorem coeff_sub (R M : ℕ) (f g : ℕ → ℂ) :
    coeff R M (fun r => f r - g r) = coeff R M f - coeff R M g := by
  simp only [coeff, sub_mul, sum_sub_distrib, mul_sub]

private theorem coeff_sum {ι : Type*} (R M : ℕ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    coeff R M (fun r => ∑ c ∈ s, f c r) = ∑ c ∈ s, coeff R M (f c) := by
  simp only [coeff, sum_mul]
  rw [sum_comm, mul_sum]

private theorem prime_product (M A B : ℕ) :
    ∑ p ∈ Ioc A B, prime p * prime (M - p) = (mass M A B : ℂ) := by
  simp only [mass, firstPrimes, sum_filter, prime, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> by_cases hq : (M - p).Prime <;> simp [hp, hq]

private theorem model_product {M A B : ℕ} (hb : B ≤ M) (c : ℕ × ℕ) :
    ∑ p ∈ Ioc A B, model c p * model c (M - p) =
      ((B - A : ℕ) : ℂ) * (amplitude c.1 ^ 2 * ex (-((c.2 : ℝ) * M / c.1))) := by
  have hterm (p : ℕ) (hp : p ∈ Ioc A B) :
      model c p * model c (M - p) = amplitude c.1 ^ 2 * ex (-((c.2 : ℝ) * M / c.1)) := by
    rw [model, model, mul_mul_mul_comm, ← sq, ← ex_add, Nat.cast_sub ((mem_Ioc.mp hp).2.trans hb)]
    congr 2
    ring
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, Nat.card_Ioc]

private theorem sum_centers (Q : ℕ) (F : ℕ × ℕ → ℂ) :
    ∑ c ∈ fareyCenters Q, F c =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q), F (q, a) := by
  rw [fareyCenters, sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  have hs : (range (Q + 1)).filter (fun a => a < q ∧ a.Coprime q) =
      (range q).filter (·.Coprime q) := by
    have := (mem_Icc.mp hq).2
    ext a
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [← hs, sum_filter]

/-- On intervals with the complementary summand in the full block, the complete
models yield exactly the interval length times the truncated singular series. -/
theorem discrepancy_eq {N M A B : ℕ} (hn : 0 < N) (hm : M < 5 * N)
    (hb : B ≤ 2 * N) (hbm : B ≤ M) (hc : ∀ p ∈ Ioc A B, M - p ∈ Ioc N (2 * N)) :
    discrepancy N M A B = mass M A B - ((B - A : ℕ) : ℝ) * truncated N M := by
  have hs : ∑ c ∈ fareyCenters (cutoff N), coeff (5 * N) M (pairGrid (model c) N A B) =
      ((B - A : ℕ) : ℂ) * ∑ q ∈ Icc 1 (cutoff N), amplitude q ^ 2 * ramanujanSum q M := by
    rw [sum_centers, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [coeff_pairGrid hn hm hb hc, model_product hbm, ramanujanSum, mul_sum]
  unfold discrepancy remainderGrid
  rw [coeff_sub, coeff_pairGrid hn hm hb hc, prime_product,
    coeff_sum _ _ _ (fun c => pairGrid (model c) N A B), hs, Complex.sub_re,
    Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rfl

theorem discrepancy_add (N M : ℕ) {A B C : ℕ} (hab : A ≤ B) (hbc : B ≤ C) :
    discrepancy N M A B + discrepancy N M B C = discrepancy N M A C := by
  have h (r : ℕ) : remainderGrid N A C r = remainderGrid N A B r + remainderGrid N B C r := by
    simp only [remainderGrid, pairGrid, ← grid_add _ _ _ hab hbc, mul_add, sum_add_distrib]
    ring
  simp only [discrepancy, coeff, h, add_mul, sum_add_distrib, mul_add, Complex.add_re]

/-- Pad the sequence of first summands with zeros past the top of the block. -/
def prefixError (N M t : ℕ) : ℝ := discrepancy N M N (min (N + t) (2 * N))

private theorem increment {a b : ℕ} (N M : ℕ) (hab : a ≤ b) :
    prefixError N M b - prefixError N M a =
      discrepancy N M (min (N + a) (2 * N)) (min (N + b) (2 * N)) := by
  unfold prefixError
  rw [← discrepancy_add N M (A := N) (B := min (N + a) (2 * N)) (by omega) (by omega :
    min (N + a) (2 * N) ≤ min (N + b) (2 * N)), add_sub_cancel_left]

/-- A single maximum covers all subintervals, including target-dependent choices. -/
theorem abs_discrepancy_le {N A B J : ℕ} (M : ℕ) (hj : N ≤ 2 ^ J)
    (ha : N ≤ A) (hab : A ≤ B) (hb : B ≤ 2 * N) :
    |discrepancy N M A B| ≤ 2 * maxDev (prefixError N M) J 0 := by
  have h := increment N M (show A - N ≤ B - N by omega)
  rw [show min (N + (A - N)) (2 * N) = A by omega,
    show min (N + (B - N)) (2 * N) = B by omega] at h
  have ht (t : ℕ) (ht : t ≤ N) :
      |prefixError N M t - prefixError N M 0| ≤ maxDev (prefixError N M) J 0 := by
    simpa only [zero_add] using le_maxDev (prefixError N M) (y := 0) (ht.trans hj)
  rw [← h, two_mul]
  refine (abs_sub_le _ (prefixError N M 0) _).trans (add_le_add (ht _ (by omega)) ?_)
  rw [abs_sub_comm]
  exact ht _ (by omega)

/-- Rademacher–Menshov converts a bound linear in interval length into a
simultaneous estimate at a cost of two powers of the number of levels. -/
theorem sum_maxDev_sq_le {N : ℕ} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ A B, N ≤ A → A ≤ B → B ≤ 2 * N →
      ∑ M ∈ range (5 * N), discrepancy N M A B ^ 2 ≤ K * (↑(B - A) : ℝ)) (J : ℕ) :
    ∑ M ∈ range (5 * N), maxDev (prefixError N M) J 0 ^ 2 ≤
      ((J : ℝ) + 1) ^ 2 * (K * (2 : ℝ) ^ J) := by
  have hlev (j : ℕ) (hj : j ≤ J) :
      ∑ M ∈ range (5 * N), blockSq (prefixError N M) J j 0 ≤ K * (2 : ℝ) ^ J := by
    unfold blockSq
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ range (2 ^ (J - j)), K * (2 : ℝ) ^ j := by
        refine sum_le_sum fun i _ => ?_
        have hi : 0 + (i + 1) * 2 ^ j = 0 + i * 2 ^ j + 2 ^ j := by ring
        rw [hi]
        simp only [increment N _ (Nat.le_add_right (0 + i * 2 ^ j) (2 ^ j))]
        have bounds (a d : ℕ) :
            N ≤ min (N + a) (2 * N) ∧ min (N + a) (2 * N) ≤ min (N + (a + d)) (2 * N) ∧
            min (N + (a + d)) (2 * N) ≤ 2 * N ∧
            min (N + (a + d)) (2 * N) - min (N + a) (2 * N) ≤ d := by omega
        obtain ⟨ha, hab, hb, hlen⟩ := bounds (0 + i * 2 ^ j) (2 ^ j)
        refine (h _ _ ha hab hb).trans (mul_le_mul_of_nonneg_left ?_ hk)
        exact_mod_cast hlen
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_pow, Nat.cast_ofNat,
          mul_left_comm, ← pow_add, Nat.sub_add_cancel hj]
  calc
    _ ≤ ∑ M ∈ range (5 * N), ((J : ℝ) + 1) * (blockSq (prefixError N M) J 0 0 +
          ∑ j ∈ range J, blockSq (prefixError N M) J j 0) :=
      sum_le_sum fun M _ => maxDev_sq_le _ _ _
    _ ≤ ((J : ℝ) + 1) * (K * (2 : ℝ) ^ J + ∑ _j ∈ range J, K * (2 : ℝ) ^ J) := by
      rw [← mul_sum, sum_add_distrib, sum_comm (s := range (5 * N)) (t := range J)]
      exact mul_le_mul_of_nonneg_left (add_le_add (hlev 0 (Nat.zero_le _))
        (sum_le_sum fun j hj => hlev j (mem_range.mp hj).le)) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; ring

end

end GaloisForLFunctions.Goldbach.CircleMethod.Intervals
