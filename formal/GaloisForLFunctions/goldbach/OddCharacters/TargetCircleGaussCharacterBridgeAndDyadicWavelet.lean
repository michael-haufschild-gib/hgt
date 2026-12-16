import GaloisForLFunctions.PrimeExponentialSums.MajorArcs
import GaloisForLFunctions.goldbach.CircleMethod.MinorArcL2Obstruction

/-!
# Phase-Free Target-Circle Identity, Half-Target Compression, Mod-`4` Subgrid Dichotomy, and Gauss-Sum Odd/Even Character Bridge

Evaluating the discrete circle method at modulus `R = M` equal to the even Goldbach target `M`
itself (or `R = m = M / 2` on the central band `(8 N / 3, 4 N)`) eliminates the oscillating target
phase `e(-M r / M) = 1` identically and bridges the additive circle method (`Route ARC`) directly
to the multiplicative odd-vs-even Dirichlet character deficit (`Route ODD`):

1. **Phase-free target-circle and half-target-circle Goldbach identities
   (`targetCircle_goldbach_eq_unphased_mean_sq`,
   `halfTargetCircle_dyadicGoldbach_eq_unphased_mean_sq`):**
   For any `M ≥ 2` and `u : ℕ → ℝ`,
   `∑_{1 ≤ a < M} u(a) u(M - a) = (1 / M) ∑_{r < M} (∑_{1 ≤ n < M} u(n) e(n r / M))²`.
   For dyadic primes in `(N, 2 N]` (`N ≥ 2`) and any `m` with `4 N < 3 m` and `m < 2 N`,
   `dyadicGoldbachWeight N (2 m) = (1 / m) ∑_{b < m} (dyadicPrimeGridSum m N b)²`.

2. **Mod-`4` parity dichotomy of `50%` even/odd target-circle subgrids
   (`targetCircle_even_odd_subgrid_eq_half_of_odd`,
   `targetCircle_even_odd_subgrid_mod_four_split`):**
   For any odd-supported weight `u` (`∀ j, u (2 j) = 0`), when `m` is odd (`2 m ≡ 2 (mod 4)`), both
   the even-frequency subgrid `{2 b : b < m}` and the odd-frequency subgrid `{2 b + 1 : b < m}`
   equal `(1 / 2) G_u(2 m)`. When `m = 2 k` is even (`4 k ≡ 0 (mod 4)`), `{2 b : b < 2 k}` equals
   `(1 / 2) (G_u(2 k) + G_u(4 k) + ∑_{2 k < a < 4 k} u(a) u(6 k - a))` while `{2 b + 1 : b < 2 k}`
   equals `(1 / 2) (G_u(4 k) - G_u(2 k) - ∑_{2 k < a < 4 k} u(a) u(6 k - a))`.

3. **Exact Gauss-sum odd/even character layer Rosetta Stone and mod-`4` negative collapse
   (`sum_primitive_divisor_layer_eq_gauss_character_deficit`,
   `mod_four_primitive_layer_eq_neg_two_chi4_sq`):**
   For every `d ≥ 1`, finite `S ⊆ ℕ` coprime to `d`, and real weight `u`,
   `∑_{a < d, Coprime a d} (∑_{n ∈ S} u(n) e(n a / d))² = (1 / φ(d)) ∑_{χ mod d} χ(-1) ‖phaseCoeff 1 χ‖² ‖∑_{n ∈ S} u(n) χ(n)‖²`.
   At `d = 4`, the unique primitive character is odd, collapsing the primitive mod-`4` layer to
   `-2 (∑_{n ∈ S, n % 4 = 1} u(n) - ∑_{n ∈ S, n % 4 = 3} u(n))² ≤ 0`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.Goldbach.CircleMethod
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Phase-Free Target-Circle and Half-Target-Circle Goldbach Identities -/

/-- Additive Goldbach convolution `G_u(M) = ∑_{1 ≤ a < M} u(a) u(M - a)`. -/
def targetGoldbachConv (M : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Ico 1 M, u a * u (M - a)

/-- Additive exponential sum `û_R(r) = ∑_{1 ≤ n < R} u(n) e(n r / R)` on `Ico 1 R`. -/
def targetCircleFourier (R : ℕ) (u : ℕ → ℝ) (r : ℕ) : ℂ :=
  ∑ n ∈ Ico 1 R, (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (R : ℝ))

/-- **Phase-free target-circle Goldbach identity (`M ≥ 2`):**
on the circle `ℤ/Mℤ` of modulus equal to the target `M` itself, `e(-M r / M) = 1` vanishes and
`G_u(M) = (1 / M) ∑_{r < M} û_M(r)²` holds identically in `ℂ`. -/
theorem targetCircle_goldbach_eq_unphased_mean_sq {M : ℕ} (hM : 2 ≤ M) (u : ℕ → ℝ) :
    ((targetGoldbachConv M u : ℝ) : ℂ) =
      (1 / (M : ℂ)) * ∑ r ∈ range M, targetCircleFourier M u r ^ 2 := by
  have hM0 : 0 < M := by omega
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hexp : ∀ r ∈ range M,
      targetCircleFourier M u r ^ 2 =
        ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (M : ℝ)) := by
    intro r _
    unfold targetCircleFourier
    rw [sq, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n₂ _ => ?_
    have hph :
        ex ((n₁ : ℝ) * (r : ℝ) / (M : ℝ)) * ex ((n₂ : ℝ) * (r : ℝ) / (M : ℝ)) =
          ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (M : ℝ)) := by
      rw [← ex_add]
      have harg :
          (n₁ : ℝ) * (r : ℝ) / (M : ℝ) + (n₂ : ℝ) * (r : ℝ) / (M : ℝ) =
            ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (r : ℝ) / (M : ℝ) +
              ((r : ℤ) : ℝ) := by
        push_cast
        field_simp [hMr]
        ring
      rw [harg, ex_add_int]
    rw [Complex.ofReal_mul]
    calc
      (u n₁ : ℂ) * ex ((n₁ : ℝ) * (r : ℝ) / (M : ℝ)) *
          ((u n₂ : ℂ) * ex ((n₂ : ℝ) * (r : ℝ) / (M : ℝ)))
        = (u n₁ : ℂ) * (u n₂ : ℂ) *
            (ex ((n₁ : ℝ) * (r : ℝ) / (M : ℝ)) * ex ((n₂ : ℝ) * (r : ℝ) / (M : ℝ))) := by ring
      _ = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (M : ℝ)) := by rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ n₁ ∈ Ico 1 M,
      ∑ r ∈ range M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (M : ℝ)) =
        (M : ℂ) * ((u n₁ * u (M - n₁) : ℝ) : ℂ) := by
    intro n₁ hn₁
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    rw [sum_comm]
    have hrow : ∀ n₂ ∈ Ico 1 M,
        ∑ r ∈ range M,
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (M : ℝ)) =
          if n₂ = M - n₁ then (M : ℂ) * ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
      intro n₂ hn₂
      obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂
      rw [← mul_sum]
      have hd : |(((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ))| < (M : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [sum_ex_mul_div hM0 hd]
      by_cases heq : n₂ = M - n₁
      · have hzeq : (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) = 0 := by omega
        rw [if_pos hzeq, if_pos heq, mul_comm]
      · have hzne : (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) ≠ 0 := by omega
        rw [if_neg hzne, if_neg heq, mul_zero]
    rw [sum_congr rfl hrow, sum_ite_eq' (Ico 1 M) (M - n₁),
      if_pos (mem_Ico.mpr ⟨by omega, by omega⟩)]
  rw [sum_congr rfl hinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hMc]
  unfold targetGoldbachConv
  push_cast
  rfl

/-- **Phase-free half-target-circle dyadic Goldbach identity on `(8 N / 3, 4 N)`:**
whenever `N ≥ 2`, `4 N < 3 m`, and `m < 2 N`, neither `p₁ + p₂ = m` nor `p₁ + p₂ = 3 m` can occur
for `p₁, p₂ ∈ (N, 2 N]`, so the unphased mean of `(dyadicPrimeGridSum m N b)²` over `b ∈ range m`
recovers `dyadicGoldbachWeight N (2 m)` identically. -/
theorem halfTargetCircle_dyadicGoldbach_eq_unphased_mean_sq {N m : ℕ}
    (_hN : 2 ≤ N) (hlo : 4 * N < 3 * m) (hhi : m < 2 * N) :
    (dyadicGoldbachWeight N (2 * m) : ℂ) =
      (1 / (m : ℂ)) * ∑ b ∈ range m, dyadicPrimeGridSum m N b ^ 2 := by
  have hm0 : 0 < m := by omega
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hexp : ∀ b ∈ range m,
      dyadicPrimeGridSum m N b ^ 2 =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) * (b : ℝ) / (m : ℝ)) := by
    intro b _
    unfold dyadicPrimeGridSum
    rw [sq, sum_mul]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p₂ _ => ?_
    have hph :
        ex ((p₁ : ℝ) * (b : ℝ) / (m : ℝ)) * ex ((p₂ : ℝ) * (b : ℝ) / (m : ℝ)) =
          ex ((((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) * (b : ℝ) / (m : ℝ)) := by
      rw [← ex_add]
      have harg :
          (p₁ : ℝ) * (b : ℝ) / (m : ℝ) + (p₂ : ℝ) * (b : ℝ) / (m : ℝ) =
            ((((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * (b : ℝ) / (m : ℝ) +
              (((2 * b : ℕ) : ℤ) : ℝ) := by
        push_cast
        field_simp [hmr]
        ring
      rw [harg, ex_add_int]
    rw [Complex.ofReal_mul]
    calc
      (Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * (b : ℝ) / (m : ℝ)) *
          ((Real.log p₂ : ℂ) * ex ((p₂ : ℝ) * (b : ℝ) / (m : ℝ)))
        = (Real.log p₁ : ℂ) * (Real.log p₂ : ℂ) *
            (ex ((p₁ : ℝ) * (b : ℝ) / (m : ℝ)) * ex ((p₂ : ℝ) * (b : ℝ) / (m : ℝ))) := by ring
      _ = ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)) *
            ex ((((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) * (b : ℝ) / (m : ℝ)) := by
          rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ p₁ ∈ P,
      ∑ b ∈ range m, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) * (b : ℝ) / (m : ℝ)) =
        (m : ℂ) * ∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ = 2 * m),
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) := by
    intro p₁ hp₁
    obtain ⟨h1_gt, h1_le⟩ := mem_Ioc.mp (mem_filter.mp hp₁).1
    rw [sum_comm]
    have hrow : ∀ p₂ ∈ P,
        ∑ b ∈ range m,
            ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
              ex ((((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) * (b : ℝ) / (m : ℝ)) =
          (m : ℂ) *
            (if p₁ + p₂ = 2 * m then ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) else 0) := by
      intro p₂ hp₂
      obtain ⟨h2_gt, h2_le⟩ := mem_Ioc.mp (mem_filter.mp hp₂).1
      rw [← mul_sum]
      have hd : |(((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ))| < (m : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [sum_ex_mul_div hm0 hd]
      by_cases heq : p₁ + p₂ = 2 * m
      · have hzeq : (((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) = 0 := by omega
        rw [if_pos hzeq, if_pos heq, mul_comm]
      · have hzne : (((p₁ + p₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) ≠ 0 := by omega
        rw [if_neg hzne, if_neg heq, mul_zero, mul_zero]
    rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
  rw [sum_congr rfl hinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hmc]
  unfold dyadicGoldbachWeight
  push_cast
  rfl

/-! ## §2. Mod-`4` Parity Dichotomy of `50%` Even/Odd Target-Circle Subgrids -/

private lemma sum_ex_mul_div_mod_target {q : ℕ} (hq : 0 < q) (d : ℤ) :
    ∑ b ∈ range q, ex ((d : ℝ) * (b : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  have hqz_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqr_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let r : ℤ := d % (q : ℤ)
  let k : ℤ := d / (q : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg d hqz_pos.ne'
  have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos d hqz_pos
  have hd_eq : d = r + (q : ℤ) * k := (Int.emod_add_mul_ediv d (q : ℤ)).symm
  have hterm : ∀ b : ℕ,
      ex ((d : ℝ) * (b : ℝ) / (q : ℝ)) = ex ((r : ℝ) * (b : ℝ) / (q : ℝ)) := fun b => by
    have harg : (d : ℝ) * (b : ℝ) / (q : ℝ) =
        (r : ℝ) * (b : ℝ) / (q : ℝ) + (((k * (b : ℤ) : ℤ) : ℝ)) := by
      have hdc : (d : ℝ) = (r : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hd_eq
      rw [hdc]; push_cast; field_simp [hqr_ne]
    rw [harg, ex_add_int]
  simp_rw [hterm]
  have hsum := sum_ex_mul_div (R := q) hq (d := r)
    (abs_lt.mpr ⟨by linarith only [hr_nonneg, hqz_pos], hr_lt⟩)
  rw [hsum]
  have hdvd_iff : (r = 0) ↔ ((q : ℤ) ∣ d) := Int.dvd_iff_emod_eq_zero.symm
  by_cases hdvd : (q : ℤ) ∣ d
  · rw [if_pos (hdvd_iff.mpr hdvd), if_pos hdvd]
  · rw [if_neg (fun h => hdvd (hdvd_iff.mp h)), if_neg hdvd]

private lemma sum_range_two_mul_complex (F : ℕ → ℂ) :
    ∀ m : ℕ, ∑ r ∈ range (2 * m), F r = ∑ b ∈ range m, (F (2 * b) + F (2 * b + 1))
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul_complex F m, Finset.sum_range_succ]
      ring

private lemma even_subgrid_sum_eq_multiples {m : ℕ} (hm : 1 ≤ m) (u : ℕ → ℝ) :
    (1 / ((2 * m : ℕ) : ℂ)) * ∑ b ∈ range m, targetCircleFourier (2 * m) u (2 * b) ^ 2 =
      ((1 / 2 : ℝ) : ℂ) *
        ∑ n₁ ∈ Ico 1 (2 * m), ∑ n₂ ∈ Ico 1 (2 * m),
          if n₁ + n₂ = m ∨ n₁ + n₂ = 2 * m ∨ n₁ + n₂ = 3 * m
          then ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
  have hm0 : 0 < m := by omega
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hexp : ∀ b ∈ range m,
      targetCircleFourier (2 * m) u (2 * b) ^ 2 =
        ∑ n₁ ∈ Ico 1 (2 * m), ∑ n₂ ∈ Ico 1 (2 * m),
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) : ℝ) * (b : ℝ) / (m : ℝ)) := by
    intro b _
    unfold targetCircleFourier
    rw [sq, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n₂ _ => ?_
    have hph :
        ex ((n₁ : ℝ) * ((2 * b : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) *
            ex ((n₂ : ℝ) * ((2 * b : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
          ex ((((n₁ + n₂ : ℕ) : ℤ) : ℝ) * (b : ℝ) / (m : ℝ)) := by
      rw [← ex_add]
      congr 1
      push_cast
      have h1 : (n₁ : ℝ) * (2 * (b : ℝ)) / (2 * (m : ℝ)) = (n₁ : ℝ) * (b : ℝ) / (m : ℝ) := by
        field_simp [hmr]
      have h2 : (n₂ : ℝ) * (2 * (b : ℝ)) / (2 * (m : ℝ)) = (n₂ : ℝ) * (b : ℝ) / (m : ℝ) := by
        field_simp [hmr]
      rw [h1, h2]
      ring
    rw [Complex.ofReal_mul]
    calc
      (u n₁ : ℂ) * ex ((n₁ : ℝ) * ((2 * b : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) *
          ((u n₂ : ℂ) * ex ((n₂ : ℝ) * ((2 * b : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)))
        = (u n₁ : ℂ) * (u n₂ : ℂ) *
            (ex ((n₁ : ℝ) * ((2 * b : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) *
              ex ((n₂ : ℝ) * ((2 * b : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))) := by ring
      _ = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) : ℝ) * (b : ℝ) / (m : ℝ)) := by rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ n₁ ∈ Ico 1 (2 * m),
      ∑ b ∈ range m, ∑ n₂ ∈ Ico 1 (2 * m),
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) : ℝ) * (b : ℝ) / (m : ℝ)) =
        (m : ℂ) * ∑ n₂ ∈ Ico 1 (2 * m),
          if n₁ + n₂ = m ∨ n₁ + n₂ = 2 * m ∨ n₁ + n₂ = 3 * m
          then ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
    intro n₁ hn₁
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n₂ hn₂ => ?_
    obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂
    rw [← mul_sum, sum_ex_mul_div_mod_target hm0 ((n₁ + n₂ : ℕ) : ℤ)]
    have hdvd_iff :
        ((m : ℤ) ∣ ((n₁ + n₂ : ℕ) : ℤ)) ↔
          (n₁ + n₂ = m ∨ n₁ + n₂ = 2 * m ∨ n₁ + n₂ = 3 * m) := by
      rw [Int.ofNat_dvd]
      constructor
      · rintro ⟨q, hq⟩
        have hq_pos : 0 < q := by
          by_contra h0
          have hqz : q = 0 := by omega
          subst hqz; omega
        have hq_lt4 : q < 4 := by
          by_contra h4
          have hge : 4 * m ≤ m * q := by nlinarith
          omega
        rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl
        · left; simpa using hq
        · right; left; linarith
        · right; right; linarith
      · rintro (h1 | h2 | h3)
        · exact ⟨1, by omega⟩
        · exact ⟨2, by omega⟩
        · exact ⟨3, by omega⟩
    by_cases hmult : n₁ + n₂ = m ∨ n₁ + n₂ = 2 * m ∨ n₁ + n₂ = 3 * m
    · rw [if_pos (hdvd_iff.mpr hmult), if_pos hmult, mul_comm]
    · rw [if_neg (fun h => hmult (hdvd_iff.mp h)), if_neg hmult, mul_zero, mul_zero]
  rw [sum_congr rfl hinner, ← mul_sum]
  have hcancel : (1 / ((2 * m : ℕ) : ℂ)) * (m : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hmc]
  rw [← mul_assoc, hcancel]

/-- **Exact `50% / 50%` target-circle subgrid equipartition for `2 m ≡ 2 (mod 4)` (`m` odd):**
when `m` is odd and `u` is supported on odd integers (`∀ j, u (2 j) = 0`), both the even-frequency
and odd-frequency halves of `ℤ/(2m)ℤ` equal `(1 / 2) G_u(2 m)`. -/
theorem targetCircle_even_odd_subgrid_eq_half_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : m % 2 = 1)
    {u : ℕ → ℝ} (hu_even : ∀ j : ℕ, u (2 * j) = 0) :
    (1 / ((2 * m : ℕ) : ℂ)) * ∑ b ∈ range m, targetCircleFourier (2 * m) u (2 * b) ^ 2 =
        (((1 / 2 : ℝ) * targetGoldbachConv (2 * m) u : ℝ) : ℂ) ∧
      (1 / ((2 * m : ℕ) : ℂ)) * ∑ b ∈ range m, targetCircleFourier (2 * m) u (2 * b + 1) ^ 2 =
        (((1 / 2 : ℝ) * targetGoldbachConv (2 * m) u : ℝ) : ℂ) := by
  have heven_part :
      (1 / ((2 * m : ℕ) : ℂ)) * ∑ b ∈ range m, targetCircleFourier (2 * m) u (2 * b) ^ 2 =
        (((1 / 2 : ℝ) * targetGoldbachConv (2 * m) u : ℝ) : ℂ) := by
    rw [even_subgrid_sum_eq_multiples hm u]
    have hinner : ∀ n₁ ∈ Ico 1 (2 * m),
        ∑ n₂ ∈ Ico 1 (2 * m),
            (if n₁ + n₂ = m ∨ n₁ + n₂ = 2 * m ∨ n₁ + n₂ = 3 * m
             then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) =
          ((u n₁ * u (2 * m - n₁) : ℝ) : ℂ) := by
      intro n₁ hn₁
      obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
      have hrow : ∀ n₂ ∈ Ico 1 (2 * m),
          (if n₁ + n₂ = m ∨ n₁ + n₂ = 2 * m ∨ n₁ + n₂ = 3 * m
           then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) =
            if n₂ = 2 * m - n₁ then ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
        intro n₂ _
        by_cases hn1_odd : n₁ % 2 = 1
        · by_cases hn2_odd : n₂ % 2 = 1
          · have hne_m : n₁ + n₂ ≠ m := by omega
            have hne_3m : n₁ + n₂ ≠ 3 * m := by omega
            by_cases heq2m : n₂ = 2 * m - n₁
            · have hsum2m : n₁ + n₂ = 2 * m := by omega
              rw [if_pos (Or.inr (Or.inl hsum2m)), if_pos heq2m]
            · have hne_2m : n₁ + n₂ ≠ 2 * m := by omega
              rw [if_neg (by tauto), if_neg heq2m]
          · have hu2 : u n₂ = 0 := by
              have h2 : n₂ = 2 * (n₂ / 2) := by omega
              rw [h2, hu_even]
            simp [hu2]
        · have hu1 : u n₁ = 0 := by
            have h1 : n₁ = 2 * (n₁ / 2) := by omega
            rw [h1, hu_even]
          simp [hu1]
      rw [sum_congr rfl hrow, sum_ite_eq' (Ico 1 (2 * m)) (2 * m - n₁),
        if_pos (mem_Ico.mpr ⟨by omega, by omega⟩)]
    rw [sum_congr rfl hinner]
    unfold targetGoldbachConv
    push_cast
    rfl
  refine ⟨heven_part, ?_⟩
  have htot := targetCircle_goldbach_eq_unphased_mean_sq (by omega : 2 ≤ 2 * m) u
  rw [sum_range_two_mul_complex, sum_add_distrib, mul_add, heven_part] at htot
  have hid :
      (((targetGoldbachConv (2 * m) u : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) * targetGoldbachConv (2 * m) u : ℝ) : ℂ) +
          (((1 / 2 : ℝ) * targetGoldbachConv (2 * m) u : ℝ) : ℂ) := by
    push_cast; ring
  linear_combination -htot + hid

/-- **Exact mod-`4` half-modulus splitting and top-`2`-adic sign inversion for `M = 4 k`:**
when `M = 4 k` (`k ≥ 1`) and `u` is supported on odd integers (`∀ j, u (2 j) = 0`), the `50%`
even-frequency subgrid picks up `G_u(2 k) + ∑_{2 k < a < 4 k} u(a) u(6 k - a)`, forcing the
odd-frequency top-`2`-adic subgrid to subtract `(1 / 2) (G_u(2 k) + ∑_{2 k < a < 4 k} u(a) u(6 k - a))`. -/
theorem targetCircle_even_odd_subgrid_mod_four_split {k : ℕ} (hk : 1 ≤ k)
    {u : ℕ → ℝ} (_hu_even : ∀ j : ℕ, u (2 * j) = 0) :
    (1 / ((4 * k : ℕ) : ℂ)) * ∑ b ∈ range (2 * k), targetCircleFourier (4 * k) u (2 * b) ^ 2 =
        (((1 / 2 : ℝ) *
          (targetGoldbachConv (2 * k) u + targetGoldbachConv (4 * k) u +
            ∑ a ∈ Ioo (2 * k) (4 * k), u a * u (6 * k - a)) : ℝ) : ℂ) ∧
      (1 / ((4 * k : ℕ) : ℂ)) *
          ∑ b ∈ range (2 * k), targetCircleFourier (4 * k) u (2 * b + 1) ^ 2 =
        (((1 / 2 : ℝ) *
          (targetGoldbachConv (4 * k) u - targetGoldbachConv (2 * k) u -
            ∑ a ∈ Ioo (2 * k) (4 * k), u a * u (6 * k - a)) : ℝ) : ℂ) := by
  have h4k_eq : 2 * (2 * k) = 4 * k := by omega
  have heven_part :
      (1 / ((4 * k : ℕ) : ℂ)) * ∑ b ∈ range (2 * k), targetCircleFourier (4 * k) u (2 * b) ^ 2 =
        (((1 / 2 : ℝ) *
          (targetGoldbachConv (2 * k) u + targetGoldbachConv (4 * k) u +
            ∑ a ∈ Ioo (2 * k) (4 * k), u a * u (6 * k - a)) : ℝ) : ℂ) := by
    have hbase := even_subgrid_sum_eq_multiples (m := 2 * k) (by omega) u
    rw [h4k_eq, show 3 * (2 * k) = 6 * k by omega] at hbase
    rw [hbase]
    have hsplit3 : ∀ n₁ ∈ Ico 1 (4 * k),
        ∑ n₂ ∈ Ico 1 (4 * k),
            (if n₁ + n₂ = 2 * k ∨ n₁ + n₂ = 4 * k ∨ n₁ + n₂ = 6 * k
             then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) =
          (if n₁ < 2 * k then ((u n₁ * u (2 * k - n₁) : ℝ) : ℂ) else 0) +
            ((u n₁ * u (4 * k - n₁) : ℝ) : ℂ) +
            (if 2 * k < n₁ then ((u n₁ * u (6 * k - n₁) : ℝ) : ℂ) else 0) := by
      intro n₁ hn₁
      obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
      have hterm : ∀ n₂ ∈ Ico 1 (4 * k),
          (if n₁ + n₂ = 2 * k ∨ n₁ + n₂ = 4 * k ∨ n₁ + n₂ = 6 * k
           then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) =
            (if n₁ < 2 * k ∧ n₂ = 2 * k - n₁ then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) +
              (if n₂ = 4 * k - n₁ then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) +
              (if 2 * k < n₁ ∧ n₂ = 6 * k - n₁ then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) := by
        intro n₂ hn₂
        obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂
        have h1_iff : (n₁ + n₂ = 2 * k) ↔ (n₁ < 2 * k ∧ n₂ = 2 * k - n₁) := by omega
        have h2_iff : (n₁ + n₂ = 4 * k) ↔ (n₂ = 4 * k - n₁) := by omega
        have h3_iff : (n₁ + n₂ = 6 * k) ↔ (2 * k < n₁ ∧ n₂ = 6 * k - n₁) := by omega
        by_cases hc1 : n₁ + n₂ = 2 * k
        · have hnot2 : ¬ (n₂ = 4 * k - n₁) := by omega
          have hnot3 : ¬ (2 * k < n₁ ∧ n₂ = 6 * k - n₁) := by omega
          rw [if_pos (Or.inl hc1), if_pos (h1_iff.mp hc1), if_neg hnot2, if_neg hnot3]
          ring
        · by_cases hc2 : n₁ + n₂ = 4 * k
          · have hnot1 : ¬ (n₁ < 2 * k ∧ n₂ = 2 * k - n₁) := by omega
            have hnot3 : ¬ (2 * k < n₁ ∧ n₂ = 6 * k - n₁) := by omega
            rw [if_pos (Or.inr (Or.inl hc2)), if_neg hnot1, if_pos (h2_iff.mp hc2), if_neg hnot3]
            ring
          · by_cases hc3 : n₁ + n₂ = 6 * k
            · have hnot1 : ¬ (n₁ < 2 * k ∧ n₂ = 2 * k - n₁) := by omega
              have hnot2 : ¬ (n₂ = 4 * k - n₁) := by omega
              rw [if_pos (Or.inr (Or.inr hc3)), if_neg hnot1, if_neg hnot2,
                if_pos (h3_iff.mp hc3)]
              ring
            · have hnot1 : ¬ (n₁ < 2 * k ∧ n₂ = 2 * k - n₁) := fun h => hc1 (h1_iff.mpr h)
              have hnot2 : ¬ (n₂ = 4 * k - n₁) := fun h => hc2 (h2_iff.mpr h)
              have hnot3 : ¬ (2 * k < n₁ ∧ n₂ = 6 * k - n₁) := fun h => hc3 (h3_iff.mpr h)
              rw [if_neg (by tauto), if_neg hnot1, if_neg hnot2, if_neg hnot3]
              ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib]
      congr 1
      · congr 1
        · by_cases hlt : n₁ < 2 * k
          · simp only [hlt, true_and, ite_true]
            rw [sum_ite_eq' (Ico 1 (4 * k)) (2 * k - n₁),
              if_pos (mem_Ico.mpr ⟨by omega, by omega⟩)]
          · simp [hlt]
        · rw [sum_ite_eq' (Ico 1 (4 * k)) (4 * k - n₁),
            if_pos (mem_Ico.mpr ⟨by omega, by omega⟩)]
      · by_cases hgt : 2 * k < n₁
        · simp only [hgt, true_and, ite_true]
          rw [sum_ite_eq' (Ico 1 (4 * k)) (6 * k - n₁),
            if_pos (mem_Ico.mpr ⟨by omega, by omega⟩)]
        · simp [hgt]
    rw [sum_congr rfl hsplit3, sum_add_distrib, sum_add_distrib]
    have hsum1 :
        ∑ n₁ ∈ Ico 1 (4 * k),
            (if n₁ < 2 * k then ((u n₁ * u (2 * k - n₁) : ℝ) : ℂ) else 0) =
          ((targetGoldbachConv (2 * k) u : ℝ) : ℂ) := by
      rw [← sum_filter]
      have hset : (Ico 1 (4 * k)).filter (fun n₁ => n₁ < 2 * k) = Ico 1 (2 * k) := by
        ext n₁; simp only [mem_filter, mem_Ico]; omega
      rw [hset]
      unfold targetGoldbachConv
      push_cast; rfl
    have hsum2 :
        ∑ n₁ ∈ Ico 1 (4 * k), ((u n₁ * u (4 * k - n₁) : ℝ) : ℂ) =
          ((targetGoldbachConv (4 * k) u : ℝ) : ℂ) := by
      unfold targetGoldbachConv
      push_cast; rfl
    have hsum3 :
        ∑ n₁ ∈ Ico 1 (4 * k),
            (if 2 * k < n₁ then ((u n₁ * u (6 * k - n₁) : ℝ) : ℂ) else 0) =
          ((∑ a ∈ Ioo (2 * k) (4 * k), u a * u (6 * k - a) : ℝ) : ℂ) := by
      rw [← sum_filter]
      have hset : (Ico 1 (4 * k)).filter (fun n₁ => 2 * k < n₁) = Ioo (2 * k) (4 * k) := by
        ext n₁; simp only [mem_filter, mem_Ico, mem_Ioo]; omega
      rw [hset]
      push_cast; rfl
    rw [hsum1, hsum2, hsum3]
    push_cast; ring
  refine ⟨heven_part, ?_⟩
  have htot := targetCircle_goldbach_eq_unphased_mean_sq (by omega : 2 ≤ 4 * k) u
  have hsplit_tot :
      ∑ r ∈ range (4 * k), targetCircleFourier (4 * k) u r ^ 2 =
        (∑ b ∈ range (2 * k), targetCircleFourier (4 * k) u (2 * b) ^ 2) +
          (∑ b ∈ range (2 * k), targetCircleFourier (4 * k) u (2 * b + 1) ^ 2) := by
    have h1 := sum_range_two_mul_complex (fun r => targetCircleFourier (4 * k) u r ^ 2) (2 * k)
    rw [h4k_eq, sum_add_distrib] at h1
    exact h1
  rw [hsplit_tot, mul_add, heven_part] at htot
  have hid :
      (((targetGoldbachConv (4 * k) u : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) *
            (targetGoldbachConv (2 * k) u + targetGoldbachConv (4 * k) u +
              ∑ a ∈ Ioo (2 * k) (4 * k), u a * u (6 * k - a)) : ℝ) : ℂ) +
          (((1 / 2 : ℝ) *
            (targetGoldbachConv (4 * k) u - targetGoldbachConv (2 * k) u -
              ∑ a ∈ Ioo (2 * k) (4 * k), u a * u (6 * k - a)) : ℝ) : ℂ) := by
    push_cast; ring
  linear_combination -htot + hid

/-! ## §3. Exact Gauss-Sum Odd/Even Character Layer Rosetta Stone and Mod-`4` Negative Collapse -/

private lemma phaseCoeff_unit_eq {d : ℕ} [NeZero d] (v : (ZMod d)ˣ)
    (χ : DirichletCharacter ℂ d) :
    phaseCoeff (v : ZMod d) χ = χ (v : ZMod d) * phaseCoeff 1 χ := by
  unfold phaseCoeff RHTower.dirichletCharacterFourierCoeff
  rw [mul_sum]
  refine sum_bij'
    (fun x _ => (v : ZMod d) * x)
    (fun y _ => ((v⁻¹ : (ZMod d)ˣ) : ZMod d) * y)
    (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _)
    (fun x _ => by
      rw [← mul_assoc]
      have hinv : (((v⁻¹ : (ZMod d)ˣ) : ZMod d) * (v : ZMod d)) = 1 := by
        exact_mod_cast Units.inv_mul v
      rw [hinv, one_mul])
    (fun y _ => by
      rw [← mul_assoc]
      have hmul : ((v : ZMod d) * ((v⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
        exact_mod_cast Units.mul_inv v
      rw [hmul, one_mul])
    (fun x _ => ?_)
  have hphase : addPhase 1 ((v : ZMod d) * x) = addPhase (v : ZMod d) x := by
    unfold addPhase
    rw [one_mul]
  have hv_inv : χ (v : ZMod d) * χ⁻¹ (v : ZMod d) = 1 := by
    change (χ * χ⁻¹) (v : ZMod d) = 1
    rw [mul_inv_cancel, MulChar.one_apply v.isUnit]
  rw [map_mul, hphase, ← mul_assoc, ← mul_assoc, hv_inv, one_mul]

private lemma conj_dirichlet_apply {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (x : ZMod d) :
    (starRingEnd ℂ) (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · let z := χ x
    let w := χ⁻¹ x
    have hzw : z * w = 1 := by
      change (χ * χ⁻¹) x = 1
      rw [mul_inv_cancel, MulChar.one_apply hx]
    have hzn : ‖z‖ ≤ 1 := DirichletCharacter.norm_le_one χ x
    have hwn : ‖w‖ ≤ 1 := DirichletCharacter.norm_le_one χ⁻¹ x
    have hprod : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, hzw, norm_one]
    have hnorm1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
    have hzz : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      norm_num
    calc
      (starRingEnd ℂ) z = (w * z) * (starRingEnd ℂ) z := by rw [mul_comm w z, hzw, one_mul]
      _ = w * (z * (starRingEnd ℂ) z) := by ring
      _ = w := by rw [hzz, mul_one]
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx, map_zero]

private lemma conj_addPhase_one_eq_neg {d : ℕ} [NeZero d] (x : ZMod d) :
    (starRingEnd ℂ) (addPhase 1 x) = addPhase 1 (-x) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  let y : ZMod d := -x
  have hcast_x : ((x.val : ℕ) : ZMod d) = x := ZMod.natCast_zmod_val x
  have hcast_y : ((y.val : ℕ) : ZMod d) = y := ZMod.natCast_zmod_val y
  have hdvd : d ∣ (x.val + y.val) := by
    have hz : ((x.val + y.val : ℕ) : ZMod d) = 0 := by
      rw [Nat.cast_add, hcast_x, hcast_y]
      exact add_neg_cancel x
    have hm0 : (x.val + y.val) % d = 0 := by
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hm0
  rcases hdvd with ⟨k, hk⟩
  have hx_ph : addPhase 1 x = ex (1 * (x.val : ℝ) / (d : ℝ)) := by
    have h1 : (1 : ZMod d) = ((1 : ℕ) : ZMod d) := Nat.cast_one.symm
    conv_lhs => rw [h1, ← hcast_x]
    rw [addPhase_natCast 1 x.val]
    push_cast; rfl
  have hy_ph : addPhase 1 (-x) = ex (1 * (y.val : ℝ) / (d : ℝ)) := by
    have h1 : (1 : ZMod d) = ((1 : ℕ) : ZMod d) := Nat.cast_one.symm
    change addPhase 1 y = _
    conv_lhs => rw [h1, ← hcast_y]
    rw [addPhase_natCast 1 y.val]
    push_cast; rfl
  rw [hx_ph, hy_ph, conj_ex]
  have harg :
      -(1 * (x.val : ℝ) / (d : ℝ)) =
        1 * (y.val : ℝ) / (d : ℝ) + ((-(k : ℤ) : ℤ) : ℝ) := by
    have hkc : (x.val : ℝ) + (y.val : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
    push_cast
    apply mul_right_cancel₀ hdr
    rw [neg_mul, div_mul_cancel₀ _ hdr, add_mul, div_mul_cancel₀ _ hdr]
    linarith
  rw [harg, ex_add_int]

private lemma phaseCoeff_one_inv_eq {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :
    phaseCoeff 1 χ⁻¹ = χ (-1) * (starRingEnd ℂ) (phaseCoeff 1 χ) := by
  have hconj : (starRingEnd ℂ) (phaseCoeff 1 χ) = χ (-1) * phaseCoeff 1 χ⁻¹ := by
    unfold phaseCoeff RHTower.dirichletCharacterFourierCoeff
    rw [map_sum]
    have hterm : ∀ x : ZMod d,
        (starRingEnd ℂ) (χ⁻¹ x * addPhase 1 x) = χ x * addPhase 1 (-x) := fun x => by
      rw [map_mul, conj_dirichlet_apply χ⁻¹ x, inv_inv, conj_addPhase_one_eq_neg x]
    rw [sum_congr rfl fun x _ => hterm x, mul_sum]
    refine sum_bij'
      (fun x _ => -x)
      (fun y _ => -y)
      (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _)
      (fun x _ => neg_neg x)
      (fun y _ => neg_neg y)
      (fun x _ => ?_)
    have hneg : (-x : ZMod d) = (-1 : ZMod d) * x := by ring
    rw [inv_inv, hneg, map_mul]
    have hsq : χ (-1) * χ (-1) = 1 := by
      rw [← map_mul, show (-1 : ZMod d) * (-1 : ZMod d) = 1 by ring, map_one]
    rw [← mul_assoc, ← mul_assoc, hsq, one_mul]
  have hsq1 : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, show (-1 : ZMod d) * (-1 : ZMod d) = 1 by ring, map_one]
  calc
    phaseCoeff 1 χ⁻¹ = (χ (-1) * χ (-1)) * phaseCoeff 1 χ⁻¹ := by rw [hsq1, one_mul]
    _ = χ (-1) * (χ (-1) * phaseCoeff 1 χ⁻¹) := by ring
    _ = χ (-1) * (starRingEnd ℂ) (phaseCoeff 1 χ) := by rw [hconj]

private lemma sum_units_dirichlet_eq {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) :
    ∑ v : (ZMod d)ˣ, ψ (v : ZMod d) = if ψ = 1 then (d.totient : ℂ) else 0 := by
  by_cases hψ : ψ = 1
  · subst hψ
    rw [if_pos rfl]
    have h1 : ∀ v : (ZMod d)ˣ, (1 : DirichletCharacter ℂ d) (v : ZMod d) = 1 :=
      fun v => MulChar.one_apply v.isUnit
    rw [sum_congr rfl fun v _ => h1 v, sum_const, nsmul_eq_mul, mul_one]
    have hcard : (univ : Finset (ZMod d)ˣ).card = d.totient := by
      have hbij : (univ : Finset (ZMod d)ˣ).card = ((range d).filter (·.Coprime d)).card := by
        refine card_bij' (fun v _ => (v : ZMod d).val)
          (fun a ha => ZMod.unitOfCoprime a (mem_filter.mp ha).2)
          (fun v _ => ?_) (fun _ _ => mem_univ _)
          (fun v _ => ?_) (fun a ha => ?_)
        · rw [mem_filter, mem_range]
          refine ⟨ZMod.val_lt (v : ZMod d), ?_⟩
          exact (ZMod.isUnit_iff_coprime (v : ZMod d).val d).mp
            (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
        · apply Units.ext
          rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
        · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)]
      rw [hbij, Nat.totient]
      congr 1
      exact filter_congr fun _ _ => Nat.coprime_comm
    exact_mod_cast hcard
  · rw [if_neg hψ]
    have hex_ne : ∃ u₀ : (ZMod d)ˣ, ψ (u₀ : ZMod d) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hψ
      apply MulChar.ext'
      intro x
      by_cases hx : IsUnit x
      · rcases hx with ⟨u, rfl⟩
        rw [MulChar.one_apply u.isUnit]
        exact hall u
      · rw [MulChar.map_nonunit ψ hx, MulChar.map_nonunit 1 hx]
    obtain ⟨u₀, hu₀⟩ := hex_ne
    have hshift :
        ∑ v : (ZMod d)ˣ, ψ (v : ZMod d) =
          ψ (u₀ : ZMod d) * ∑ v : (ZMod d)ˣ, ψ (v : ZMod d) := by
      rw [mul_sum]
      refine sum_bij'
        (fun v _ => u₀⁻¹ * v)
        (fun w _ => u₀ * w)
        (fun _ _ => mem_univ _)
        (fun _ _ => mem_univ _)
        (fun v _ => mul_inv_cancel_left u₀ v)
        (fun w _ => inv_mul_cancel_left u₀ w)
        (fun v _ => ?_)
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel_left]
    have hzero : (ψ (u₀ : ZMod d) - 1) * ∑ v : (ZMod d)ˣ, ψ (v : ZMod d) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu₀)

/-- **Exact Gauss-sum odd/even character layer Rosetta Stone (`Route ARC ↔ Route ODD`):**
for every `d ≥ 1` (`[NeZero d]`), finite `S ⊆ ℕ` coprime to `d` (`∀ n ∈ S, IsUnit (n : ZMod d)`),
and real sequence `u : ℕ → ℝ`, summing the pure additive squares `(∑_{n ∈ S} u(n) e(n a / d))²` over
all reduced numerators `a ∈ (range d).filter (·.Coprime d)` equals
`(1 / φ(d)) ∑_{χ mod d} χ(-1) ‖phaseCoeff 1 χ‖² ‖∑_{n ∈ S} u(n) χ(n)‖²`. -/
theorem sum_primitive_divisor_layer_eq_gauss_character_deficit {d : ℕ} [NeZero d]
    {S : Finset ℕ} (hS : ∀ n ∈ S, IsUnit (n : ZMod d)) (u : ℕ → ℝ) :
    ∑ a ∈ (range d).filter (·.Coprime d),
        (∑ n ∈ S, (u n : ℂ) * ex ((n : ℝ) * (a : ℝ) / (d : ℝ))) ^ 2 =
      (1 / (d.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d,
          χ (-1) * ((‖phaseCoeff 1 χ‖ ^ 2 : ℝ) : ℂ) *
            ((‖∑ n ∈ S, (u n : ℂ) * χ (n : ZMod d)‖ ^ 2 : ℝ) : ℂ) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hφc : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
  let Su : DirichletCharacter ℂ d → ℂ :=
    fun χ => ∑ n ∈ S, (u n : ℂ) * χ (n : ZMod d)
  have hSu_inv : ∀ χ : DirichletCharacter ℂ d, Su χ⁻¹ = (starRingEnd ℂ) (Su χ) := by
    intro χ
    dsimp only [Su]
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_dirichlet_apply χ (n : ZMod d)]
  have hbij_units :
      ∑ a ∈ (range d).filter (·.Coprime d),
          (∑ n ∈ S, (u n : ℂ) * ex ((n : ℝ) * (a : ℝ) / (d : ℝ))) ^ 2 =
        ∑ v : (ZMod d)ˣ,
          (∑ n ∈ S, (u n : ℂ) * addPhase (v : ZMod d) (n : ZMod d)) ^ 2 := by
    refine sum_bij'
      (fun a ha => ZMod.unitOfCoprime a (mem_filter.mp ha).2)
      (fun v _ => (v : ZMod d).val)
      (fun _ _ => mem_univ _)
      (fun v _ => by
        rw [mem_filter, mem_range]
        exact ⟨ZMod.val_lt (v : ZMod d),
          (ZMod.isUnit_iff_coprime (v : ZMod d).val d).mp
            (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)⟩)
      (fun a ha => by
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)])
      (fun v _ => by
        apply Units.ext
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])
      (fun a _ => ?_)
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [ZMod.coe_unitOfCoprime, addPhase_natCast, mul_comm (a : ℝ) (n : ℝ)]
  rw [hbij_units]
  have hchar_exp : ∀ v : (ZMod d)ˣ,
      ∑ n ∈ S, (u n : ℂ) * addPhase (v : ZMod d) (n : ZMod d) =
        (d.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ d, phaseCoeff 1 χ * Su χ * χ (v : ZMod d) := by
    intro v
    have hterm : ∀ n ∈ S,
        (u n : ℂ) * addPhase (v : ZMod d) (n : ZMod d) =
          ∑ χ : DirichletCharacter ℂ d,
            (d.totient : ℂ)⁻¹ * (phaseCoeff 1 χ * ((u n : ℂ) * χ (n : ZMod d)) * χ (v : ZMod d)) := by
      intro n hn
      rw [addPhase_eq_sum (v : ZMod d) (hS n hn), mul_sum, mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [phaseCoeff_unit_eq v χ]
      ring
    rw [sum_congr rfl hterm, sum_comm, mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [← mul_sum]
    congr 1
    dsimp only [Su]
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun n _ => by ring
  have hsq_exp : ∀ v : (ZMod d)ˣ,
      (∑ n ∈ S, (u n : ℂ) * addPhase (v : ZMod d) (n : ZMod d)) ^ 2 =
        ((d.totient : ℂ)⁻¹ ^ 2) *
          ∑ χ₁ : DirichletCharacter ℂ d, ∑ χ₂ : DirichletCharacter ℂ d,
            (phaseCoeff 1 χ₁ * phaseCoeff 1 χ₂ * Su χ₁ * Su χ₂) *
              ((χ₁ * χ₂) (v : ZMod d)) := by
    intro v
    rw [hchar_exp v, mul_pow, sq (∑ χ : DirichletCharacter ℂ d, _), sum_mul_sum]
    congr 1
    refine sum_congr rfl fun χ₁ _ => sum_congr rfl fun χ₂ _ => ?_
    change (phaseCoeff 1 χ₁ * Su χ₁ * χ₁ (v : ZMod d)) *
        (phaseCoeff 1 χ₂ * Su χ₂ * χ₂ (v : ZMod d)) =
      (phaseCoeff 1 χ₁ * phaseCoeff 1 χ₂ * Su χ₁ * Su χ₂) * (χ₁ (v : ZMod d) * χ₂ (v : ZMod d))
    ring
  rw [sum_congr rfl fun v _ => hsq_exp v, ← mul_sum, sum_comm]
  have hcomm2 :
      (∑ χ₁ : DirichletCharacter ℂ d, ∑ v : (ZMod d)ˣ, ∑ χ₂ : DirichletCharacter ℂ d,
          (phaseCoeff 1 χ₁ * phaseCoeff 1 χ₂ * Su χ₁ * Su χ₂) * ((χ₁ * χ₂) (v : ZMod d))) =
        ∑ χ₁ : DirichletCharacter ℂ d, ∑ χ₂ : DirichletCharacter ℂ d, ∑ v : (ZMod d)ˣ,
          (phaseCoeff 1 χ₁ * phaseCoeff 1 χ₂ * Su χ₁ * Su χ₂) * ((χ₁ * χ₂) (v : ZMod d)) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hcomm2]
  have horth : ∀ χ₁ : DirichletCharacter ℂ d,
      ∑ χ₂ : DirichletCharacter ℂ d, ∑ v : (ZMod d)ˣ,
          (phaseCoeff 1 χ₁ * phaseCoeff 1 χ₂ * Su χ₁ * Su χ₂) * ((χ₁ * χ₂) (v : ZMod d)) =
        (d.totient : ℂ) *
          (χ₁ (-1) * ((‖phaseCoeff 1 χ₁‖ ^ 2 : ℝ) : ℂ) * ((‖Su χ₁‖ ^ 2 : ℝ) : ℂ)) := by
    intro χ₁
    have hrow : ∀ χ₂ : DirichletCharacter ℂ d,
        ∑ v : (ZMod d)ˣ,
            (phaseCoeff 1 χ₁ * phaseCoeff 1 χ₂ * Su χ₁ * Su χ₂) * ((χ₁ * χ₂) (v : ZMod d)) =
          if χ₂ = χ₁⁻¹ then
            (d.totient : ℂ) * (phaseCoeff 1 χ₁ * phaseCoeff 1 χ₂ * Su χ₁ * Su χ₂)
          else 0 := by
      intro χ₂
      rw [← mul_sum, sum_units_dirichlet_eq (χ₁ * χ₂)]
      have heq_iff : (χ₁ * χ₂ = 1) ↔ (χ₂ = χ₁⁻¹) := by
        constructor
        · intro h
          calc
            χ₂ = 1 * χ₂ := (one_mul χ₂).symm
            _ = (χ₁⁻¹ * χ₁) * χ₂ := by rw [inv_mul_cancel]
            _ = χ₁⁻¹ * (χ₁ * χ₂) := mul_assoc _ _ _
            _ = χ₁⁻¹ := by rw [h, mul_one]
        · rintro rfl
          exact mul_inv_cancel χ₁
      by_cases hχ₂ : χ₂ = χ₁⁻¹
      · rw [if_pos (heq_iff.mpr hχ₂), if_pos hχ₂, mul_comm]
      · rw [if_neg (fun h => hχ₂ (heq_iff.mp h)), if_neg hχ₂, mul_zero]
    rw [sum_congr rfl fun χ₂ _ => hrow χ₂, sum_ite_eq' univ χ₁⁻¹, if_pos (mem_univ _)]
    congr 1
    rw [phaseCoeff_one_inv_eq χ₁, hSu_inv χ₁]
    have hnorm_pc : phaseCoeff 1 χ₁ * (starRingEnd ℂ) (phaseCoeff 1 χ₁) =
        ((‖phaseCoeff 1 χ₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnorm_Su : Su χ₁ * (starRingEnd ℂ) (Su χ₁) = ((‖Su χ₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc
      phaseCoeff 1 χ₁ * (χ₁ (-1) * (starRingEnd ℂ) (phaseCoeff 1 χ₁)) * Su χ₁ *
          (starRingEnd ℂ) (Su χ₁)
        = χ₁ (-1) * (phaseCoeff 1 χ₁ * (starRingEnd ℂ) (phaseCoeff 1 χ₁)) *
            (Su χ₁ * (starRingEnd ℂ) (Su χ₁)) := by ring
      _ = χ₁ (-1) * ((‖phaseCoeff 1 χ₁‖ ^ 2 : ℝ) : ℂ) * ((‖Su χ₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm_pc, hnorm_Su]
  rw [sum_congr rfl fun χ₁ _ => horth χ₁, ← mul_sum]
  dsimp only [Su]
  have hcancel : ((d.totient : ℂ)⁻¹ ^ 2) * (d.totient : ℂ) = 1 / (d.totient : ℂ) := by
    rw [sq]; field_simp [hφc]
  rw [← mul_assoc, hcancel]

private lemma ex_quarter_eq_I : ex (1 / 4 : ℝ) = Complex.I := by
  rw [ex]
  have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
      (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma ex_neg_quarter_eq_neg_I : ex (-(1 / 4 : ℝ)) = -Complex.I := by
  rw [← conj_ex (1 / 4 : ℝ), ex_quarter_eq_I, Complex.conj_I]

/-- **Explicit mod-`4` negative odd-character collapse:**
for any finite set `S` of odd integers (`∀ n ∈ S, n % 2 = 1`) and real weight `u : ℕ → ℝ`, the
primitive mod-`4` target-circle layer (`a ∈ {1, 3}`) collapses to
`-2 (∑_{n ∈ S, n % 4 = 1} u(n) - ∑_{n ∈ S, n % 4 = 3} u(n))² ≤ 0`. -/
theorem mod_four_primitive_layer_eq_neg_two_chi4_sq {S : Finset ℕ}
    (hodd : ∀ n ∈ S, n % 2 = 1) (u : ℕ → ℝ) :
    (∑ n ∈ S, (u n : ℂ) * ex ((n : ℝ) * (1 : ℝ) / (4 : ℝ))) ^ 2 +
        (∑ n ∈ S, (u n : ℂ) * ex ((n : ℝ) * (3 : ℝ) / (4 : ℝ))) ^ 2 =
      -(((2 *
          ((∑ n ∈ S.filter (fun n => n % 4 = 1), u n) -
            (∑ n ∈ S.filter (fun n => n % 4 = 3), u n)) ^ 2 : ℝ)) : ℂ) := by
  set D : ℝ :=
    (∑ n ∈ S.filter (fun n => n % 4 = 1), u n) -
      (∑ n ∈ S.filter (fun n => n % 4 = 3), u n)
  have hnot1_eq3 : S.filter (fun n => ¬ n % 4 = 1) = S.filter (fun n => n % 4 = 3) := by
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hnS, hne1⟩
      have ho := hodd n hnS
      exact ⟨hnS, by omega⟩
    · rintro ⟨hnS, h3⟩
      exact ⟨hnS, by omega⟩
  have h1 :
      ∑ n ∈ S, (u n : ℂ) * ex ((n : ℝ) * (1 : ℝ) / (4 : ℝ)) = (D : ℂ) * Complex.I := by
    have hsp := (sum_filter_add_sum_filter_not S (fun n => n % 4 = 1)
      (fun n => (u n : ℂ) * ex ((n : ℝ) * (1 : ℝ) / (4 : ℝ)))).symm
    rw [hnot1_eq3] at hsp
    have hp1 :
        ∑ n ∈ S.filter (fun n => n % 4 = 1), (u n : ℂ) * ex ((n : ℝ) * (1 : ℝ) / (4 : ℝ)) =
          ((∑ n ∈ S.filter (fun n => n % 4 = 1), u n : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun n hn => ?_
      have hmod := (mem_filter.mp hn).2
      let q : ℕ := n / 4
      have hnq : n = 4 * q + 1 := by dsimp only [q]; omega
      have harg : (n : ℝ) * (1 : ℝ) / (4 : ℝ) = (1 / 4 : ℝ) + ((q : ℤ) : ℝ) := by
        have hc : (n : ℝ) = 4 * (q : ℝ) + 1 := by exact_mod_cast hnq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_quarter_eq_I]
    have hp3 :
        ∑ n ∈ S.filter (fun n => n % 4 = 3), (u n : ℂ) * ex ((n : ℝ) * (1 : ℝ) / (4 : ℝ)) =
          -((∑ n ∈ S.filter (fun n => n % 4 = 3), u n : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sum, ← sum_neg_distrib, sum_mul]
      refine sum_congr rfl fun n hn => ?_
      have hmod := (mem_filter.mp hn).2
      let q : ℕ := n / 4
      have hnq : n = 4 * q + 3 := by dsimp only [q]; omega
      have harg : (n : ℝ) * (1 : ℝ) / (4 : ℝ) = -(1 / 4 : ℝ) + (((q + 1 : ℕ) : ℤ) : ℝ) := by
        have hc : (n : ℝ) = 4 * (q : ℝ) + 3 := by exact_mod_cast hnq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_neg_quarter_eq_neg_I]
      ring
    rw [hsp, hp1, hp3]
    dsimp only [D]
    push_cast; ring
  have h3 :
      ∑ n ∈ S, (u n : ℂ) * ex ((n : ℝ) * (3 : ℝ) / (4 : ℝ)) = -(D : ℂ) * Complex.I := by
    have hsp := (sum_filter_add_sum_filter_not S (fun n => n % 4 = 1)
      (fun n => (u n : ℂ) * ex ((n : ℝ) * (3 : ℝ) / (4 : ℝ)))).symm
    rw [hnot1_eq3] at hsp
    have hp1 :
        ∑ n ∈ S.filter (fun n => n % 4 = 1), (u n : ℂ) * ex ((n : ℝ) * (3 : ℝ) / (4 : ℝ)) =
          -((∑ n ∈ S.filter (fun n => n % 4 = 1), u n : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sum, ← sum_neg_distrib, sum_mul]
      refine sum_congr rfl fun n hn => ?_
      have hmod := (mem_filter.mp hn).2
      let q : ℕ := n / 4
      have hnq : n = 4 * q + 1 := by dsimp only [q]; omega
      have harg : (n : ℝ) * (3 : ℝ) / (4 : ℝ) = -(1 / 4 : ℝ) + (((3 * q + 1 : ℕ) : ℤ) : ℝ) := by
        have hc : (n : ℝ) = 4 * (q : ℝ) + 1 := by exact_mod_cast hnq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_neg_quarter_eq_neg_I]
      ring
    have hp3 :
        ∑ n ∈ S.filter (fun n => n % 4 = 3), (u n : ℂ) * ex ((n : ℝ) * (3 : ℝ) / (4 : ℝ)) =
          ((∑ n ∈ S.filter (fun n => n % 4 = 3), u n : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun n hn => ?_
      have hmod := (mem_filter.mp hn).2
      let q : ℕ := n / 4
      have hnq : n = 4 * q + 3 := by dsimp only [q]; omega
      have harg : (n : ℝ) * (3 : ℝ) / (4 : ℝ) = (1 / 4 : ℝ) + (((3 * q + 2 : ℕ) : ℤ) : ℝ) := by
        have hc : (n : ℝ) = 4 * (q : ℝ) + 3 := by exact_mod_cast hnq
        rw [hc]; push_cast; ring
      rw [harg, ex_add_int, ex_quarter_eq_I]
    rw [hsp, hp1, hp3]
    dsimp only [D]
    push_cast; ring
  rw [h1, h3]
  calc
    ((D : ℂ) * Complex.I) ^ 2 + (-(D : ℂ) * Complex.I) ^ 2
      = 2 * (D : ℂ) ^ 2 * (Complex.I ^ 2) := by ring
    _ = 2 * (D : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
    _ = -(((2 * D ^ 2 : ℝ)) : ℂ) := by push_cast; ring

#print axioms targetCircle_goldbach_eq_unphased_mean_sq
#print axioms halfTargetCircle_dyadicGoldbach_eq_unphased_mean_sq
#print axioms targetCircle_even_odd_subgrid_eq_half_of_odd
#print axioms targetCircle_even_odd_subgrid_mod_four_split
#print axioms sum_primitive_divisor_layer_eq_gauss_character_deficit
#print axioms mod_four_primitive_layer_eq_neg_two_chi4_sq

end
end GaloisForLFunctions.Goldbach.OddCharacters
