import GaloisForLFunctions.goldbach.CircleMethod.BandMatchedMinimalHalfGridAndEdgeSpike

/-!
# Three-Layer Prime-Square Half-Grid Circle Method, Within-Fiber Primitive `L²` Variance, and Supra-`√N` Unique-Divisor Decoupling

On the minimal band-matched half-grid `R' = p₀²` (`R = 2 p₀²`) for any odd prime `p₀` with
`N ≤ p₀²` (`N ≥ 2`), the divisor lattice of `p₀²` reduces to `{1, p₀, p₀²}`, splitting the circle
method into a nonnegative modulo-`2 p₀` congruence layer (`p₀ ∣ r`) and a single primitive `p₀²`
layer (`¬ p₀ ∣ r`):

1. **Exact two-piece prime-square half-grid decomposition and pure reality
   (`dyadicGoldbach_eq_mod_two_mul_add_primitive_sq_layer`,
   `im_primitive_prime_sq_layer_eq_zero`):**
   For every odd prime `p₀` (`p₀.Prime`, `3 ≤ p₀`), `N ≥ 2` with `N ≤ p₀²`, and in-band half-target
   `K ∈ Icc (N + 1) (2 * N - 1)`,
   `(dyadicGoldbachWeight N (2 * K) : ℂ) = (1 / p₀) * modGoldbachWeight N (2 * p₀) (2 * K) + primitivePrimeSqLayer p₀ N K`,
   forcing `(primitivePrimeSqLayer p₀ N K).im = 0`.

2. **Exact within-fiber primitive `L²` variance, antidiagonal Cauchy–Schwarz ceiling, and primitive
   `L²` domination (`sum_norm_sq_primitive_prime_sq_layer_eq`,
   `modGoldbachWeight_le_sum_residue_sq`, `primitive_prime_sq_layer_l2_dominates_mod_mainTerm`):**
   `(1 / p₀²) ∑_{a < p₀², ¬ p₀ ∣ a} ‖S_{2 p₀², N}(a)‖² = ∑_{p ∈ P_N} (log p)² - (1 / p₀) ∑_{u < 2 p₀} A(u)²`,
   while `modGoldbachWeight N (2 * p₀) (2 * K) ≤ ∑_{u < 2 p₀} A(u)²` and each class mod `2 p₀` hits
   `Ioc N (2 * N)` at most `N / (2 * p₀) + 1` times. Whenever
   `2 * ((N / (2 * p₀) + 1) : ℝ) * log (2 * N) ≤ p₀ * log N`, the primitive `p₀²`-layer `L²` norm
   dominates `(1 / p₀) * modGoldbachWeight N (2 * p₀) (2 * K)` at every in-band target `2 K`.

3. **Supra-`√N` unique prime-divisor disjointness and multi-prime-square decoupling
   (`card_supra_sqrt_prime_divisors_half_diff_le_one`, `sum_supra_sqrt_prime_sq_layers_eq`):**
   Across any finite set `Q` of odd primes `p₀` satisfying `N < p₀²`, every off-diagonal prime pair
   `p₁ + p₂ ≠ 2 K` in `(N, 2 N]²` satisfies `(p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)` for at most
   one `p₀ ∈ Q`, yielding an exact multi-prime-square decoupling identity.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact Two-Piece Prime-Square Half-Grid Decomposition and Pure Reality -/

/-- Modulo-`m` dyadic Goldbach log-weighted pair count:
`∑_{p₁, p₂ ∈ P_N, (p₁ + p₂) % m = M % m} (log p₁) (log p₂)`. -/
def modGoldbachWeight (N m M : ℕ) : ℝ :=
  ∑ p₁ ∈ (Ioc N (2 * N)).filter Nat.Prime,
    ∑ p₂ ∈ ((Ioc N (2 * N)).filter Nat.Prime).filter (fun p₂ => (p₁ + p₂) % m = M % m),
      Real.log p₁ * Real.log p₂

/-- Dyadic prime log-sum restricted to a residue class `p % m = u`. -/
def residuePrimeLogSum (N m u : ℕ) : ℝ :=
  ∑ p ∈ ((Ioc N (2 * N)).filter Nat.Prime).filter (fun p => p % m = u), Real.log p

/-- Primitive `p₀²`-layer Fourier contribution on the minimal half-grid `R' = p₀²` (`R = 2 p₀²`). -/
def primitivePrimeSqLayer (p₀ N K : ℕ) : ℂ :=
  (1 / ((p₀ ^ 2 : ℕ) : ℂ)) *
    ∑ a ∈ (range (p₀ ^ 2)).filter (fun a => ¬ p₀ ∣ a),
      dyadicPrimeGridSum (2 * p₀ ^ 2) N a ^ 2 *
        ex (-((K : ℝ) * (a : ℝ) / ((p₀ ^ 2 : ℕ) : ℝ)))

private lemma sum_ex_mul_div_mod_prime_sq {q : ℕ} (hq : 0 < q) (d : ℤ) :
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

private lemma dvd_half_diff_iff_mod_two_mul {q A B : ℕ} {d : ℤ}
    (hq : 0 < q) (hdiff : (A : ℤ) - (B : ℤ) = 2 * d) :
    ((q : ℤ) ∣ d) ↔ A % (2 * q) = B % (2 * q) := by
  let a₁ := A / (2 * q)
  let a₂ := B / (2 * q)
  let r₁ := A % (2 * q)
  let r₂ := B % (2 * q)
  have h1 : 2 * q * a₁ + r₁ = A := Nat.div_add_mod A (2 * q)
  have h2 : 2 * q * a₂ + r₂ = B := Nat.div_add_mod B (2 * q)
  have hr1_lt : r₁ < 2 * q := Nat.mod_lt A (by omega)
  have hr2_lt : r₂ < 2 * q := Nat.mod_lt B (by omega)
  have hz1 : (A : ℤ) = 2 * (q : ℤ) * (a₁ : ℤ) + (r₁ : ℤ) := by exact_mod_cast h1.symm
  have hz2 : (B : ℤ) = 2 * (q : ℤ) * (a₂ : ℤ) + (r₂ : ℤ) := by exact_mod_cast h2.symm
  constructor
  · rintro ⟨k, hk⟩
    have hr_eq : (r₁ : ℤ) - (r₂ : ℤ) = 2 * (q : ℤ) * (k - (a₁ : ℤ) + (a₂ : ℤ)) := by
      linarith
    have hr_lo : -(2 * (q : ℤ)) < (r₁ : ℤ) - (r₂ : ℤ) := by omega
    have hr_hi : (r₁ : ℤ) - (r₂ : ℤ) < 2 * (q : ℤ) := by omega
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    have hk0 : k - (a₁ : ℤ) + (a₂ : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : k - (a₁ : ℤ) + (a₂ : ℤ) ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ k - (a₁ : ℤ) + (a₂ : ℤ) := by omega
        nlinarith
    have hr0 : (r₁ : ℤ) - (r₂ : ℤ) = 0 := by rw [hr_eq, hk0, mul_zero]
    exact Int.ofNat.inj (sub_eq_zero.mp hr0)
  · intro hmod
    change r₁ = r₂ at hmod
    refine ⟨(a₁ : ℤ) - (a₂ : ℤ), ?_⟩
    have hr0 : (r₁ : ℤ) = (r₂ : ℤ) := by exact_mod_cast hmod
    linarith

private lemma odd_of_dyadic_prime_sq {N p : ℕ} (hN : 2 ≤ N)
    (hp : p ∈ (Ioc N (2 * N)).filter Nat.Prime) : p % 2 = 1 := by
  obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
  have hp_gt2 : 2 < p := lt_of_le_of_lt hN (mem_Ioc.mp hmem).1
  by_contra hmod
  have hdvd2 : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases (Nat.dvd_prime hpr).mp hdvd2 with h1 | hEq <;> omega

private lemma filter_dvd_range_sq_eq_image {p₀ : ℕ} (hp₀ : 0 < p₀) :
    (range (p₀ ^ 2)).filter (fun r => p₀ ∣ r) = (range p₀).image (fun b => b * p₀) := by
  ext r
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hr_lt, k, rfl⟩
    refine ⟨k, ?_, mul_comm k p₀⟩
    have hlt : p₀ * k < p₀ * p₀ := by simpa only [sq] using hr_lt
    exact (Nat.mul_lt_mul_left hp₀).mp hlt
  · rintro ⟨b, hb_lt, rfl⟩
    refine ⟨?_, ⟨b, mul_comm b p₀⟩⟩
    rw [sq]
    exact (Nat.mul_lt_mul_right hp₀).mpr hb_lt

private lemma dyadicPrimeGridSum_mul_prime {p₀ N b : ℕ} (hp₀ : 0 < p₀) :
    dyadicPrimeGridSum (2 * p₀ ^ 2) N (b * p₀) = dyadicPrimeGridSum (2 * p₀) N b := by
  have hp0r : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀.ne'
  unfold dyadicPrimeGridSum
  refine sum_congr rfl fun p _ => ?_
  congr 2
  push_cast
  rw [sq]
  field_simp [hp0r]

private lemma nonprimitive_prime_sq_fourier_eq {p₀ N K : ℕ}
    (hN : 2 ≤ N) (hp₀ : 0 < p₀) :
    (1 / ((p₀ ^ 2 : ℕ) : ℂ)) *
        ∑ r ∈ (range (p₀ ^ 2)).filter (fun r => p₀ ∣ r),
          dyadicPrimeGridSum (2 * p₀ ^ 2) N r ^ 2 *
            ex (-((K : ℝ) * (r : ℝ) / ((p₀ ^ 2 : ℕ) : ℝ))) =
      (((1 / (p₀ : ℝ)) * modGoldbachWeight N (2 * p₀) (2 * K) : ℝ) : ℂ) := by
  have hp0r : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀.ne'
  have hp0c : (p₀ : ℂ) ≠ 0 := by exact_mod_cast hp₀.ne'
  rw [filter_dvd_range_sq_eq_image hp₀,
    sum_image (fun b₁ _ b₂ _ h => Nat.eq_of_mul_eq_mul_right hp₀ h)]
  have hrew : ∀ b ∈ range p₀,
      dyadicPrimeGridSum (2 * p₀ ^ 2) N (b * p₀) ^ 2 *
          ex (-((K : ℝ) * ((b * p₀ : ℕ) : ℝ) / ((p₀ ^ 2 : ℕ) : ℝ))) =
        dyadicPrimeGridSum (2 * p₀) N b ^ 2 * ex (-((K : ℝ) * (b : ℝ) / (p₀ : ℝ))) := by
    intro b _
    rw [dyadicPrimeGridSum_mul_prime hp₀]
    congr 1; congr 1; congr 1
    push_cast
    rw [sq]
    field_simp [hp0r]
  rw [sum_congr rfl hrew]
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hexp : ∀ b ∈ range p₀,
      dyadicPrimeGridSum (2 * p₀) N b ^ 2 * ex (-((K : ℝ) * (b : ℝ) / (p₀ : ℝ))) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) := by
    intro b _
    unfold dyadicPrimeGridSum
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p₂ _ => ?_
    have hph :
        ex ((p₁ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
            ex ((p₂ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
            ex (-((K : ℝ) * (b : ℝ) / (p₀ : ℝ))) =
          ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      field_simp [hp0r]
      ring
    rw [Complex.ofReal_mul]
    calc
      (Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
          ((Real.log p₂ : ℂ) * ex ((p₂ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ))) *
          ex (-((K : ℝ) * (b : ℝ) / (p₀ : ℝ)))
        = (Real.log p₁ : ℂ) * (Real.log p₂ : ℂ) *
            (ex ((p₁ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
              ex ((p₂ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
              ex (-((K : ℝ) * (b : ℝ) / (p₀ : ℝ)))) := by ring
      _ = ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)) *
            ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) := by
          rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ p₁ ∈ P,
      ∑ b ∈ range p₀, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) =
        (p₀ : ℂ) *
          ∑ p₂ ∈ P.filter (fun p₂ => (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)),
            ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) := by
    intro p₁ hp₁
    have ho1 := odd_of_dyadic_prime_sq hN hp₁
    rw [sum_comm]
    have hrow : ∀ p₂ ∈ P,
        ∑ b ∈ range p₀,
            ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
              ex ((((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) =
          (p₀ : ℂ) *
            (if (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)
             then ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) else 0) := by
      intro p₂ hp₂
      have ho2 := odd_of_dyadic_prime_sq hN hp₂
      let J : ℕ := (p₁ + p₂) / 2
      have h2J : p₁ + p₂ = 2 * J := by dsimp only [J]; omega
      have harg_J : ∀ b : ℕ,
          (((p₁ + p₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ) =
            (((J : ℤ) - (K : ℤ) : ℤ) : ℝ) * (b : ℝ) / (p₀ : ℝ) := fun b => by
        have hc : ((p₁ + p₂ : ℕ) : ℝ) = 2 * (J : ℝ) := by exact_mod_cast h2J
        rw [hc]
        push_cast
        field_simp [hp0r]
      simp_rw [harg_J, ← mul_sum]
      rw [sum_ex_mul_div_mod_prime_sq hp₀ ((J : ℤ) - (K : ℤ))]
      have hdvd_iff :
          ((p₀ : ℤ) ∣ ((J : ℤ) - (K : ℤ))) ↔
            (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀) := by
        refine dvd_half_diff_iff_mod_two_mul hp₀ ?_
        have hc : ((p₁ + p₂ : ℕ) : ℤ) = 2 * (J : ℤ) := by exact_mod_cast h2J
        push_cast at hc ⊢
        linarith
      by_cases hmod : (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)
      · rw [if_pos (hdvd_iff.mpr hmod), if_pos hmod, mul_comm]
      · rw [if_neg (fun h => hmod (hdvd_iff.mp h)), if_neg hmod, mul_zero, mul_zero]
    rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
  rw [sum_congr rfl hinner, ← mul_sum]
  unfold modGoldbachWeight
  have hcancel : (1 / ((p₀ ^ 2 : ℕ) : ℂ)) * (p₀ : ℂ) = 1 / (p₀ : ℂ) := by
    push_cast; rw [sq]; field_simp [hp0c]
  rw [← mul_assoc, hcancel]
  push_cast
  rfl

/-- **Exact two-piece prime-square half-grid Goldbach decomposition (`N ≤ p₀²`):**
for every `N ≥ 2`, `p₀ ≥ 1` with `N - 1 ≤ p₀²`, and `K ∈ Icc (N + 1) (2 * N - 1)`,
`(dyadicGoldbachWeight N (2 * K) : ℂ) = (1 / p₀) * modGoldbachWeight N (2 * p₀) (2 * K) + primitivePrimeSqLayer p₀ N K`. -/
theorem dyadicGoldbach_eq_mod_two_mul_add_primitive_sq_layer {p₀ N K : ℕ}
    (hN : 2 ≤ N) (hp₀ : 0 < p₀) (hNp : N - 1 ≤ p₀ ^ 2)
    (hK : K ∈ Icc (N + 1) (2 * N - 1)) :
    (dyadicGoldbachWeight N (2 * K) : ℂ) =
      (((1 / (p₀ : ℝ)) * modGoldbachWeight N (2 * p₀) (2 * K) : ℝ) : ℂ) +
        primitivePrimeSqLayer p₀ N K := by
  have hp2_pos : 0 < p₀ ^ 2 := pow_pos hp₀ 2
  rw [dyadicGoldbach_eq_minimal_halfGrid_fourier hN hp2_pos hNp hK]
  have hsplit := (sum_filter_add_sum_filter_not (range (p₀ ^ 2)) (fun r => p₀ ∣ r)
    (fun r => dyadicPrimeGridSum (2 * p₀ ^ 2) N r ^ 2 *
      ex (-((K : ℝ) * (r : ℝ) / ((p₀ ^ 2 : ℕ) : ℝ))))).symm
  rw [hsplit, mul_add, nonprimitive_prime_sq_fourier_eq hN hp₀]
  rfl

/-- **Pure reality of the primitive `p₀²`-layer Fourier sum (`N - 1 ≤ p₀²`):**
its imaginary part vanishes identically at every active target `K ∈ Icc (N + 1) (2 * N - 1)`. -/
theorem im_primitive_prime_sq_layer_eq_zero {p₀ N K : ℕ}
    (hN : 2 ≤ N) (hp₀ : 0 < p₀) (hNp : N - 1 ≤ p₀ ^ 2)
    (hK : K ∈ Icc (N + 1) (2 * N - 1)) :
    (primitivePrimeSqLayer p₀ N K).im = 0 := by
  have hEq := congrArg Complex.im
    (dyadicGoldbach_eq_mod_two_mul_add_primitive_sq_layer hN hp₀ hNp hK)
  simp only [Complex.ofReal_im, Complex.add_im, zero_add] at hEq
  exact hEq.symm

/-! ## §2. Exact Within-Fiber Primitive `L²` Variance and Primitive-Layer Domination -/

private lemma sum_norm_sq_nonprimitive_prime_sq_eq {p₀ N : ℕ} (hN : 2 ≤ N) (hp₀ : 0 < p₀) :
    (1 / ((p₀ ^ 2 : ℕ) : ℝ)) *
        ∑ r ∈ (range (p₀ ^ 2)).filter (fun r => p₀ ∣ r),
          ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N r‖ ^ 2 =
      (1 / (p₀ : ℝ)) * ∑ u ∈ range (2 * p₀), (residuePrimeLogSum N (2 * p₀) u) ^ 2 := by
  have hp0r : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀.ne'
  rw [filter_dvd_range_sq_eq_image hp₀,
    sum_image (fun b₁ _ b₂ _ h => Nat.eq_of_mul_eq_mul_right hp₀ h)]
  have hrew : ∀ b ∈ range p₀,
      ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N (b * p₀)‖ ^ 2 =
        ‖dyadicPrimeGridSum (2 * p₀) N b‖ ^ 2 :=
    fun b _ => by rw [dyadicPrimeGridSum_mul_prime hp₀]
  rw [sum_congr rfl hrew]
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hsub :
      ∑ b ∈ range p₀, ‖dyadicPrimeGridSum (2 * p₀) N b‖ ^ 2 =
        (p₀ : ℝ) * ∑ u ∈ range (2 * p₀), (residuePrimeLogSum N (2 * p₀) u) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    have hterm : ∀ b : ℕ,
        (‖dyadicPrimeGridSum (2 * p₀) N b‖ : ℂ) ^ 2 =
          ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
              ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (b : ℝ)) / ((2 * p₀ : ℕ) : ℝ)) := by
      intro b
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold dyadicPrimeGridSum
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun p₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun p₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_ex]
      have hex_d :
          ex ((p₁ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
              ex (-((p₂ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ))) =
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (b : ℝ)) / ((2 * p₀ : ℕ) : ℝ)) := by
        rw [← ex_add]
        congr 1; ring
      calc
        (Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
            ((Real.log p₂ : ℂ) * ex (-((p₂ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ))))
          = ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
              (ex ((p₁ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)) *
                ex (-((p₂ : ℝ) * (b : ℝ) / ((2 * p₀ : ℕ) : ℝ)))) := by
            push_cast; ring
        _ = _ := by rw [hex_d]
    rw [sum_congr rfl fun b _ => hterm b, sum_comm]
    have hinner : ∀ p₁ ∈ P,
        ∑ b ∈ range p₀, ∑ p₂ ∈ P,
            ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
              ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (b : ℝ)) / ((2 * p₀ : ℕ) : ℝ)) =
          (p₀ : ℂ) *
            ∑ p₂ ∈ P.filter (fun p₂ => p₂ % (2 * p₀) = p₁ % (2 * p₀)),
              ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) := by
      intro p₁ hp₁
      have ho1 := odd_of_dyadic_prime_sq hN hp₁
      rw [sum_comm]
      have hrow : ∀ p₂ ∈ P,
          ∑ b ∈ range p₀,
              ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
                ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (b : ℝ)) / ((2 * p₀ : ℕ) : ℝ)) =
            (p₀ : ℂ) *
              (if p₂ % (2 * p₀) = p₁ % (2 * p₀)
               then ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) else 0) := by
        intro p₂ hp₂
        have ho2 := odd_of_dyadic_prime_sq hN hp₂
        let m₁ := p₁ / 2
        let m₂ := p₂ / 2
        have hm1 : p₁ = 2 * m₁ + 1 := by dsimp only [m₁]; omega
        have hm2 : p₂ = 2 * m₂ + 1 := by dsimp only [m₂]; omega
        have harg_m : ∀ b : ℕ,
            (((p₁ : ℝ) - (p₂ : ℝ)) * (b : ℝ)) / ((2 * p₀ : ℕ) : ℝ) =
              (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * (b : ℝ) / (p₀ : ℝ) := fun b => by
          have hc1 : (p₁ : ℝ) = 2 * (m₁ : ℝ) + 1 := by exact_mod_cast hm1
          have hc2 : (p₂ : ℝ) = 2 * (m₂ : ℝ) + 1 := by exact_mod_cast hm2
          rw [hc1, hc2]
          push_cast
          field_simp [hp0r]
          ring
        simp_rw [harg_m, ← mul_sum]
        rw [sum_ex_mul_div_mod_prime_sq hp₀ ((m₁ : ℤ) - (m₂ : ℤ))]
        have hdvd_iff :
            ((p₀ : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ))) ↔ p₁ % (2 * p₀) = p₂ % (2 * p₀) := by
          refine dvd_half_diff_iff_mod_two_mul hp₀ ?_
          have hc1 : (p₁ : ℤ) = 2 * (m₁ : ℤ) + 1 := by exact_mod_cast hm1
          have hc2 : (p₂ : ℤ) = 2 * (m₂ : ℤ) + 1 := by exact_mod_cast hm2
          linarith
        by_cases hmod : p₂ % (2 * p₀) = p₁ % (2 * p₀)
        · rw [if_pos (hdvd_iff.mpr hmod.symm), if_pos hmod, mul_comm]
        · rw [if_neg (fun h => hmod (hdvd_iff.mp h).symm), if_neg hmod, mul_zero, mul_zero]
      rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
    rw [sum_congr rfl hinner, ← mul_sum]
    congr 1
    have hfib :
        ∑ u ∈ range (2 * p₀), ((residuePrimeLogSum N (2 * p₀) u : ℂ) ^ 2) =
          ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (fun p₂ => p₂ % (2 * p₀) = p₁ % (2 * p₀)),
            (Real.log p₁ : ℂ) * (Real.log p₂ : ℂ) := by
      unfold residuePrimeLogSum
      have hres : ∀ u ∈ range (2 * p₀),
          ((∑ p ∈ P.filter (fun p => p % (2 * p₀) = u), Real.log p : ℝ) : ℂ) ^ 2 =
            ∑ p₁ ∈ P,
              if p₁ % (2 * p₀) = u then
                ∑ p₂ ∈ P.filter (fun p₂ => p₂ % (2 * p₀) = u),
                  (Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)
              else 0 := by
        intro u _
        push_cast
        rw [sq, sum_mul, sum_filter]
        refine sum_congr rfl fun p₁ _ => ?_
        split_ifs
        · rw [mul_sum]
        · simp
      rw [sum_congr rfl hres, sum_comm]
      refine sum_congr rfl fun p₁ _ => ?_
      have hu_mem : p₁ % (2 * p₀) ∈ range (2 * p₀) :=
        mem_range.mpr (Nat.mod_lt p₁ (by omega))
      rw [sum_ite_eq (range (2 * p₀)) (p₁ % (2 * p₀)), if_pos hu_mem]
    simpa only [Complex.ofReal_mul] using hfib.symm
  rw [hsub]
  have hcancel : (1 / ((p₀ ^ 2 : ℕ) : ℝ)) * (p₀ : ℝ) = 1 / (p₀ : ℝ) := by
    push_cast; rw [sq]; field_simp [hp0r]
  rw [← mul_assoc, hcancel]

/-- **Exact within-fiber primitive `p₀²`-layer `L²` identity (`N ≤ 2 p₀²`):**
`(1 / p₀²) ∑_{a < p₀², ¬ p₀ ∣ a} ‖S_{2 p₀², N}(a)‖² = ∑_{p ∈ P_N} (log p)² - (1 / p₀) ∑_{u < 2 p₀} A(u)²`. -/
theorem sum_norm_sq_primitive_prime_sq_layer_eq {p₀ N : ℕ}
    (hN : 2 ≤ N) (hp₀ : 0 < p₀) (hNp : N ≤ 2 * p₀ ^ 2) :
    (1 / ((p₀ ^ 2 : ℕ) : ℝ)) *
        ∑ a ∈ (range (p₀ ^ 2)).filter (fun a => ¬ p₀ ∣ a),
          ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N a‖ ^ 2 =
      (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) -
        (1 / (p₀ : ℝ)) * ∑ u ∈ range (2 * p₀), (residuePrimeLogSum N (2 * p₀) u) ^ 2 := by
  have hp2_pos : 0 < p₀ ^ 2 := pow_pos hp₀ 2
  have htot := sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid hN hp2_pos hNp
  have hsplit := sum_filter_add_sum_filter_not (range (p₀ ^ 2)) (fun r => p₀ ∣ r)
    (fun r => ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N r‖ ^ 2)
  have hnonprim := sum_norm_sq_nonprimitive_prime_sq_eq hN hp₀
  have hmul :
      (1 / ((p₀ ^ 2 : ℕ) : ℝ)) *
          ∑ r ∈ range (p₀ ^ 2), ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N r‖ ^ 2 =
        (1 / ((p₀ ^ 2 : ℕ) : ℝ)) *
            ∑ r ∈ (range (p₀ ^ 2)).filter (fun r => p₀ ∣ r),
              ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N r‖ ^ 2 +
          (1 / ((p₀ ^ 2 : ℕ) : ℝ)) *
            ∑ a ∈ (range (p₀ ^ 2)).filter (fun a => ¬ p₀ ∣ a),
              ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N a‖ ^ 2 := by
    rw [← hsplit, mul_add]
  linarith

/-- **Antidiagonal Cauchy–Schwarz ceiling on `modGoldbachWeight N m M` (`m ≥ 1`):**
`modGoldbachWeight N m M ≤ ∑_{u < m} (residuePrimeLogSum N m u)²` for every target `M`. -/
theorem modGoldbachWeight_le_sum_residue_sq {N m : ℕ} (hm : 0 < m) (M : ℕ) :
    modGoldbachWeight N m M ≤ ∑ u ∈ range m, (residuePrimeLogSum N m u) ^ 2 := by
  let P := (Ioc N (2 * N)).filter Nat.Prime
  let r₀ := M % m
  let partner : ℕ → ℕ := fun u => (r₀ + m - u) % m
  have hpartner_mem : ∀ u ∈ range m, partner u ∈ range m :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  have hpartner_invol : ∀ u ∈ range m, partner (partner u) = u := by
    intro u hu
    have hu_lt : u < m := mem_range.mp hu
    have hr₀_lt : r₀ < m := Nat.mod_lt M hm
    dsimp only [partner]
    by_cases hur : u ≤ r₀
    · have h1 : (r₀ + m - u) % m = r₀ - u := by
        rw [show r₀ + m - u = (r₀ - u) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show r₀ + m - (r₀ - u) = u + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hu_lt]
    · have h1 : (r₀ + m - u) % m = r₀ + m - u := Nat.mod_eq_of_lt (by omega)
      rw [h1, show r₀ + m - (r₀ + m - u) = u by omega, Nat.mod_eq_of_lt hu_lt]
  have hconv :
      modGoldbachWeight N m M =
        ∑ u ∈ range m, residuePrimeLogSum N m u * residuePrimeLogSum N m (partner u) := by
    unfold modGoldbachWeight residuePrimeLogSum
    have hterm : ∀ u ∈ range m,
        (∑ p₁ ∈ P.filter (fun p => p % m = u), Real.log p₁) *
            (∑ p₂ ∈ P.filter (fun p => p % m = partner u), Real.log p₂) =
          ∑ p₁ ∈ P,
            if p₁ % m = u then
              ∑ p₂ ∈ P.filter (fun p₂ => (p₁ + p₂) % m = M % m),
                Real.log p₁ * Real.log p₂
            else 0 := by
      intro u hu
      have hu_lt : u < m := mem_range.mp hu
      have hr₀_lt : r₀ < m := Nat.mod_lt M hm
      rw [sum_filter, sum_mul]
      refine sum_congr rfl fun p₁ _ => ?_
      split_ifs with hp₁_u
      · rw [mul_sum]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext p₂
        simp only [mem_filter]
        refine and_congr_right fun _ => ?_
        rw [Nat.add_mod, hp₁_u]
        dsimp only [partner, r₀]
        constructor
        · intro hp2_eq
          rw [hp2_eq]
          by_cases hur : u ≤ M % m
          · have h1 : (M % m + m - u) % m = M % m - u := by
              rw [show M % m + m - u = (M % m - u) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show u + (M % m - u) = M % m by omega, Nat.mod_eq_of_lt hr₀_lt]
          · have h1 : (M % m + m - u) % m = M % m + m - u := Nat.mod_eq_of_lt (by omega)
            rw [h1, show u + (M % m + m - u) = (M % m) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hr₀_lt]
        · intro hsum_eq
          have hv_lt : p₂ % m < m := Nat.mod_lt p₂ hm
          by_cases huv : u + (p₂ % m) < m
          · rw [Nat.mod_eq_of_lt huv] at hsum_eq
            rw [← hsum_eq, show u + p₂ % m + m - u = p₂ % m + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
          · have hmod_sub : (u + p₂ % m) % m = u + p₂ % m - m :=
              calc
                (u + p₂ % m) % m = ((u + p₂ % m - m) + m) % m := by congr 1; omega
                _ = u + p₂ % m - m := by
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u + p₂ % m - m < m)]
            rw [hmod_sub] at hsum_eq
            rw [← hsum_eq, show u + p₂ % m - m + m - u = p₂ % m by omega,
              Nat.mod_eq_of_lt hv_lt]
      · simp
    rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [sum_ite_eq (range m) (p₁ % m), if_pos (mem_range.mpr (Nat.mod_lt p₁ hm))]
  rw [hconv]
  have hpartner_sq :
      ∑ u ∈ range m, (residuePrimeLogSum N m (partner u)) ^ 2 =
        ∑ u ∈ range m, (residuePrimeLogSum N m u) ^ 2 :=
    sum_bij' (fun u _ => partner u) (fun v _ => partner v)
      hpartner_mem hpartner_mem hpartner_invol hpartner_invol (fun _ _ => rfl)
  have hcs := sum_mul_sq_le_sq_mul_sq (range m)
    (fun u => residuePrimeLogSum N m u) (fun u => residuePrimeLogSum N m (partner u))
  rw [hpartner_sq, ← sq] at hcs
  have hrhs_nn : 0 ≤ ∑ u ∈ range m, (residuePrimeLogSum N m u) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg (∑ u ∈ range m, residuePrimeLogSum N m u * residuePrimeLogSum N m (partner u) -
    ∑ u ∈ range m, (residuePrimeLogSum N m u) ^ 2)]

private lemma card_Ioc_mod_le {N m u : ℕ} (hm : 0 < m) :
    ((Ioc N (2 * N)).filter (fun n => n % m = u)).card ≤ N / m + 1 := by
  let idx : ℕ → ℕ := fun n => (n - (N + 1)) / m
  have hmaps : ∀ n ∈ (Ioc N (2 * N)).filter (fun n => n % m = u), idx n ∈ range (N / m + 1) := by
    intro n hn
    obtain ⟨hn_ioc, _⟩ := mem_filter.mp hn
    obtain ⟨hgt, hle⟩ := mem_Ioc.mp hn_ioc
    rw [mem_range]
    dsimp only [idx]
    have hsub_le : n - (N + 1) ≤ N := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
  have hinj : Set.InjOn idx ((Ioc N (2 * N)).filter (fun n => n % m = u) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hidx
    simp only [mem_coe, mem_filter, mem_Ioc] at hn₁ hn₂
    dsimp only [idx] at hidx
    let s₁ := (n₁ - (N + 1)) % m
    let s₂ := (n₂ - (N + 1)) % m
    have hd1 := Nat.div_add_mod (n₁ - (N + 1)) m
    have hd2 := Nat.div_add_mod (n₂ - (N + 1)) m
    have hs1_lt : s₁ < m := Nat.mod_lt _ hm
    have hs2_lt : s₂ < m := Nat.mod_lt _ hm
    have hn1_eq : n₁ = (N + 1) + m * ((n₁ - (N + 1)) / m) + s₁ := by dsimp only [s₁]; omega
    have hn2_eq : n₂ = (N + 1) + m * ((n₂ - (N + 1)) / m) + s₂ := by dsimp only [s₂]; omega
    rw [hidx] at hn1_eq
    have hdiv_n1 := Nat.div_add_mod n₁ m
    have hdiv_n2 := Nat.div_add_mod n₂ m
    rw [hn₁.2] at hdiv_n1
    rw [hn₂.2] at hdiv_n2
    have hdiff_z : (s₁ : ℤ) - (s₂ : ℤ) = (m : ℤ) * (((n₁ / m : ℕ) : ℤ) - ((n₂ / m : ℕ) : ℤ)) := by
      have hz1 : (n₁ : ℤ) = (N + 1 : ℤ) + (m : ℤ) * (((n₂ - (N + 1)) / m : ℕ) : ℤ) + (s₁ : ℤ) := by
        exact_mod_cast hn1_eq
      have hz2 : (n₂ : ℤ) = (N + 1 : ℤ) + (m : ℤ) * (((n₂ - (N + 1)) / m : ℕ) : ℤ) + (s₂ : ℤ) := by
        exact_mod_cast hn2_eq
      have hm1 : (m : ℤ) * ((n₁ / m : ℕ) : ℤ) + (u : ℤ) = (n₁ : ℤ) := by exact_mod_cast hdiv_n1
      have hm2 : (m : ℤ) * ((n₂ / m : ℕ) : ℤ) + (u : ℤ) = (n₂ : ℤ) := by exact_mod_cast hdiv_n2
      linarith
    have hm_pos_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hs_lo : -(m : ℤ) < (s₁ : ℤ) - (s₂ : ℤ) := by
      have h2 : (s₂ : ℤ) < (m : ℤ) := by exact_mod_cast hs2_lt
      have h1 : (0 : ℤ) ≤ (s₁ : ℤ) := Int.natCast_nonneg s₁
      linarith
    have hs_hi : (s₁ : ℤ) - (s₂ : ℤ) < (m : ℤ) := by
      have h1 : (s₁ : ℤ) < (m : ℤ) := by exact_mod_cast hs1_lt
      have h2 : (0 : ℤ) ≤ (s₂ : ℤ) := Int.natCast_nonneg s₂
      linarith
    have hq0 : ((n₁ / m : ℕ) : ℤ) - ((n₂ / m : ℕ) : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((n₁ / m : ℕ) : ℤ) - ((n₂ / m : ℕ) : ℤ) ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ ((n₁ / m : ℕ) : ℤ) - ((n₂ / m : ℕ) : ℤ) := by omega
        nlinarith
    have hs_eq : (s₁ : ℤ) - (s₂ : ℤ) = 0 := by rw [hdiff_z, hq0, mul_zero]
    have hs_nat : s₁ = s₂ := Int.ofNat.inj (sub_eq_zero.mp hs_eq)
    rw [hs_nat] at hn1_eq
    exact hn1_eq.trans hn2_eq.symm
  calc
    ((Ioc N (2 * N)).filter (fun n => n % m = u)).card
      ≤ (range (N / m + 1)).card := card_le_card_of_injOn idx hmaps hinj
    _ = N / m + 1 := card_range _

/-- **Primitive `p₀²`-layer `L²` domination over the modulo-`2 p₀` main term:**
for `N ≥ 2`, `p₀ ≥ 1` with `N ≤ 2 p₀²`, and any target `M`, whenever
`2 * ((N / (2 * p₀) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ≤ (p₀ : ℝ) * Real.log (N : ℝ)`,
`(1 / p₀) * modGoldbachWeight N (2 * p₀) M ≤ (1 / p₀²) * ∑_{a < p₀², ¬ p₀ ∣ a} ‖S_{2 p₀², N}(a)‖²`. -/
theorem primitive_prime_sq_layer_l2_dominates_mod_mainTerm {p₀ N : ℕ}
    (hN : 2 ≤ N) (hp₀ : 0 < p₀) (hNp : N ≤ 2 * p₀ ^ 2)
    (hscale : 2 * (((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ)) ≤
      (p₀ : ℝ) * Real.log (N : ℝ))
    (M : ℕ) :
    (1 / (p₀ : ℝ)) * modGoldbachWeight N (2 * p₀) M ≤
      (1 / ((p₀ ^ 2 : ℕ) : ℝ)) *
        ∑ a ∈ (range (p₀ ^ 2)).filter (fun a => ¬ p₀ ∣ a),
          ‖dyadicPrimeGridSum (2 * p₀ ^ 2) N a‖ ^ 2 := by
  have hp0r_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show 1 ≤ 2 * N by omega)
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hres_nn : ∀ u : ℕ, 0 ≤ residuePrimeLogSum N (2 * p₀) u := by
    intro u
    unfold residuePrimeLogSum
    refine sum_nonneg fun p hp => ?_
    have hp_1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt.le
    exact Real.log_nonneg hp_1
  have hres_max : ∀ u ∈ range (2 * p₀),
      residuePrimeLogSum N (2 * p₀) u ≤
        (((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ)) := by
    intro u _
    unfold residuePrimeLogSum
    have hsub :
        (P.filter (fun p => p % (2 * p₀) = u)) ⊆
          (Ioc N (2 * N)).filter (fun n => n % (2 * p₀) = u) := by
      intro p hp
      obtain ⟨hpP, hmod⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hpP).1, hmod⟩
    calc
      ∑ p ∈ P.filter (fun p => p % (2 * p₀) = u), Real.log (p : ℝ)
        ≤ ∑ _p ∈ P.filter (fun p => p % (2 * p₀) = u), Real.log (2 * (N : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hpP, _⟩ := mem_filter.mp hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hpP).2.pos
          have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hpP).1).2
          exact Real.log_le_log hp_pos hp_le
      _ = (((P.filter (fun p => p % (2 * p₀) = u)).card : ℝ)) * Real.log (2 * (N : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ)) := by
          have hc : (P.filter (fun p => p % (2 * p₀) = u)).card ≤ N / (2 * p₀) + 1 :=
            (card_le_card hsub).trans (card_Ioc_mod_le (by omega))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_nonneg h2N1)
  have hsum_res :
      ∑ u ∈ range (2 * p₀), residuePrimeLogSum N (2 * p₀) u = ∑ p ∈ P, Real.log (p : ℝ) := by
    unfold residuePrimeLogSum
    have hterm : ∀ u ∈ range (2 * p₀),
        ∑ p ∈ P.filter (fun p => p % (2 * p₀) = u), Real.log (p : ℝ) =
          ∑ p ∈ P, if p % (2 * p₀) = u then Real.log (p : ℝ) else 0 :=
      fun _ _ => sum_filter _ _
    rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_ite_eq (range (2 * p₀)) (p % (2 * p₀)),
      if_pos (mem_range.mpr (Nat.mod_lt p (by omega)))]
  have hsum_log_le_sq :
      Real.log (N : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) ≤ ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp_gt : N < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hp_1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log hN0 (by exact_mod_cast hp_gt.le))
      (Real.log_nonneg hp_1)
  have hhalf_energy :
      2 * ((1 / (p₀ : ℝ)) * ∑ u ∈ range (2 * p₀), (residuePrimeLogSum N (2 * p₀) u) ^ 2) ≤
        ∑ p ∈ P, (Real.log (p : ℝ)) ^ 2 := by
    have hsq_le :
        ∑ u ∈ range (2 * p₀), (residuePrimeLogSum N (2 * p₀) u) ^ 2 ≤
          ((((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ))) *
            ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [← hsum_res, mul_sum]
      refine sum_le_sum fun u hu => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hres_max u hu) (hres_nn u)
    have hsum_p_nn : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [← hsum_res]
      exact sum_nonneg fun u _ => hres_nn u
    have h1 :
        2 * ((1 / (p₀ : ℝ)) * ∑ u ∈ range (2 * p₀), (residuePrimeLogSum N (2 * p₀) u) ^ 2) ≤
          ((2 * (((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ))) / (p₀ : ℝ)) *
            ∑ p ∈ P, Real.log (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le (show (0 : ℝ) ≤ 2 * (1 / (p₀ : ℝ)) by positivity)
      linarith [show 2 * (1 / (p₀ : ℝ)) *
          (((((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ))) *
            ∑ p ∈ P, Real.log (p : ℝ)) =
        ((2 * (((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ))) / (p₀ : ℝ)) *
          ∑ p ∈ P, Real.log (p : ℝ) by ring]
    have h2 :
        ((2 * (((N / (2 * p₀) + 1 : ℕ) : ℝ)) * Real.log (2 * (N : ℝ))) / (p₀ : ℝ)) ≤
          Real.log (N : ℝ) :=
      (div_le_iff₀ hp0r_pos).mpr (by linarith)
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 hsum_p_nn).trans hsum_log_le_sq)
  have hmod_le := mul_le_mul_of_nonneg_left
    (modGoldbachWeight_le_sum_residue_sq (N := N) (by omega : 0 < 2 * p₀) M)
    (show (0 : ℝ) ≤ 1 / (p₀ : ℝ) by positivity)
  dsimp only [P] at hhalf_energy
  rw [sum_norm_sq_primitive_prime_sq_layer_eq hN hp₀ hNp]
  linarith

/-! ## §3. Supra-`√N` Unique Prime-Divisor Disjointness and Multi-Prime-Square Decoupling -/

/-- **Supra-`√N` unique prime-divisor disjointness (`N < p₀²` across `Q`):**
for `N ≥ 2`, `K ∈ Icc (N + 1) (2 * N - 1)`, and any off-diagonal prime pair `p₁, p₂ ∈ P_N` with
`p₁ + p₂ ≠ 2 K`, at most one prime `p₀ ∈ Q` satisfies `(p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)`. -/
theorem card_supra_sqrt_prime_divisors_half_diff_le_one {N K : ℕ}
    (hN : 2 ≤ N) (hK : K ∈ Icc (N + 1) (2 * N - 1))
    {Q : Finset ℕ} (hQ : ∀ p₀ ∈ Q, p₀.Prime ∧ N < p₀ ^ 2)
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ (Ioc N (2 * N)).filter Nat.Prime)
    (hp₂ : p₂ ∈ (Ioc N (2 * N)).filter Nat.Prime) (hne : p₁ + p₂ ≠ 2 * K) :
    (Q.filter (fun p₀ => (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀))).card ≤ 1 := by
  obtain ⟨hK_lo, hK_hi⟩ := mem_Icc.mp hK
  have ho1 := odd_of_dyadic_prime_sq hN hp₁
  have ho2 := odd_of_dyadic_prime_sq hN hp₂
  obtain ⟨h1_gt, h1_le⟩ := mem_Ioc.mp (mem_filter.mp hp₁).1
  obtain ⟨h2_gt, h2_le⟩ := mem_Ioc.mp (mem_filter.mp hp₂).1
  let J : ℕ := (p₁ + p₂) / 2
  have h2J : p₁ + p₂ = 2 * J := by dsimp only [J]; omega
  have hJK_ne : J ≠ K := by omega
  let m : ℕ := if K < J then J - K else K - J
  have hm_pos : 0 < m := by dsimp only [m]; split_ifs <;> omega
  have hm_lt_N : m < N := by dsimp only [m, J]; split_ifs <;> omega
  refine Finset.card_le_one.mpr fun p₀ hp₀_mem q₀ hq₀_mem => ?_
  by_contra hne_pq
  obtain ⟨hp₀Q, hmod_p⟩ := mem_filter.mp hp₀_mem
  obtain ⟨hq₀Q, hmod_q⟩ := mem_filter.mp hq₀_mem
  obtain ⟨hp₀_pr, hp₀_sq⟩ := hQ p₀ hp₀Q
  obtain ⟨hq₀_pr, hq₀_sq⟩ := hQ q₀ hq₀Q
  have hdvd_z_p : (p₀ : ℤ) ∣ ((J : ℤ) - (K : ℤ)) :=
    (dvd_half_diff_iff_mod_two_mul hp₀_pr.pos (by
      have hc : ((p₁ + p₂ : ℕ) : ℤ) = 2 * (J : ℤ) := by exact_mod_cast h2J
      push_cast at hc ⊢; linarith)).mpr hmod_p
  have hdvd_z_q : (q₀ : ℤ) ∣ ((J : ℤ) - (K : ℤ)) :=
    (dvd_half_diff_iff_mod_two_mul hq₀_pr.pos (by
      have hc : ((p₁ + p₂ : ℕ) : ℤ) = 2 * (J : ℤ) := by exact_mod_cast h2J
      push_cast at hc ⊢; linarith)).mpr hmod_q
  have hm_z : (m : ℤ) = (J : ℤ) - (K : ℤ) ∨ (m : ℤ) = -((J : ℤ) - (K : ℤ)) := by
    dsimp only [m]
    by_cases hKJ : K < J
    · left; rw [if_pos hKJ]; omega
    · right; rw [if_neg hKJ]; omega
  have hdvd_m_p : p₀ ∣ m := by
    apply Int.ofNat_dvd.mp
    rcases hm_z with hEq | hEq
    · rwa [hEq]
    · rw [hEq]; exact dvd_neg.mpr hdvd_z_p
  have hdvd_m_q : q₀ ∣ m := by
    apply Int.ofNat_dvd.mp
    rcases hm_z with hEq | hEq
    · rwa [hEq]
    · rw [hEq]; exact dvd_neg.mpr hdvd_z_q
  have hcop : Nat.Coprime p₀ q₀ := (Nat.coprime_primes hp₀_pr hq₀_pr).mpr hne_pq
  have hdvd_prod : p₀ * q₀ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hdvd_m_p hdvd_m_q
  have hprod_le : p₀ * q₀ ≤ m := Nat.le_of_dvd hm_pos hdvd_prod
  have hsq_lt : (p₀ * q₀) ^ 2 < p₀ ^ 2 * q₀ ^ 2 := by
    calc
      (p₀ * q₀) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hprod_le 2
      _ < N ^ 2 := Nat.pow_lt_pow_left hm_lt_N two_ne_zero
      _ = N * N := sq N
      _ < p₀ ^ 2 * q₀ ^ 2 := Nat.mul_lt_mul'' hp₀_sq hq₀_sq
  have hsq_eq : (p₀ * q₀) ^ 2 = p₀ ^ 2 * q₀ ^ 2 := mul_pow p₀ q₀ 2
  omega

/-- **Multi-prime-square decoupling identity across any supra-`√N` prime set `Q`:**
summing `p₀ * dyadicGoldbachWeight N (2 K)` over `p₀ ∈ Q` separates the exact diagonal `p₁ + p₂ = 2 K`
into `(∑_{p₀ ∈ Q} (p₀ - 1)) * dyadicGoldbachWeight N (2 K)` and weights every off-diagonal pair
`p₁ + p₂ ≠ 2 K` by the `{0, 1}`-valued hit count `#(Q.filter (· divides half-diff))`. -/
theorem sum_supra_sqrt_prime_sq_layers_eq {N K : ℕ}
    (hN : 2 ≤ N) (hK : K ∈ Icc (N + 1) (2 * N - 1))
    {Q : Finset ℕ} (hQ : ∀ p₀ ∈ Q, p₀.Prime ∧ N < p₀ ^ 2) :
    (∑ p₀ ∈ Q, ((p₀ : ℝ) - 1)) * dyadicGoldbachWeight N (2 * K) =
      (∑ p₁ ∈ (Ioc N (2 * N)).filter Nat.Prime,
        ∑ p₂ ∈ ((Ioc N (2 * N)).filter Nat.Prime).filter (fun p₂ => p₁ + p₂ ≠ 2 * K),
          Real.log p₁ * Real.log p₂ *
            ((Q.filter (fun p₀ => (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀))).card : ℝ)) +
      ∑ p₀ ∈ Q, (p₀ : ℝ) * (primitivePrimeSqLayer p₀ N K).re := by
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hsingle : ∀ p₀ ∈ Q,
      (p₀ : ℝ) * dyadicGoldbachWeight N (2 * K) =
        modGoldbachWeight N (2 * p₀) (2 * K) + (p₀ : ℝ) * (primitivePrimeSqLayer p₀ N K).re := by
    intro p₀ hp₀
    obtain ⟨hp₀_pr, hp₀_sq⟩ := hQ p₀ hp₀
    have hp0r : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀_pr.pos.ne'
    have hEq := congrArg Complex.re
      (dyadicGoldbach_eq_mod_two_mul_add_primitive_sq_layer hN hp₀_pr.pos (by omega) hK)
    simp only [Complex.ofReal_re, Complex.add_re] at hEq
    rw [hEq, mul_add]
    congr 1
    field_simp [hp0r]
  have hmod_split : ∀ p₀ ∈ Q,
      modGoldbachWeight N (2 * p₀) (2 * K) =
        dyadicGoldbachWeight N (2 * K) +
          ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ ≠ 2 * K),
            if (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)
            then Real.log p₁ * Real.log p₂ else 0 := by
    intro p₀ _
    unfold modGoldbachWeight dyadicGoldbachWeight
    dsimp only [P]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [sum_filter (p := fun p₂ => (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)),
      sum_filter (p := fun p₂ => p₁ + p₂ = 2 * K),
      sum_filter (p := fun p₂ => p₁ + p₂ ≠ 2 * K), ← sum_add_distrib]
    refine sum_congr rfl fun p₂ _ => ?_
    by_cases heq : p₁ + p₂ = 2 * K
    · simp [heq]
    · by_cases hmod : (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)
      · simp [heq, hmod]
      · simp [heq, hmod]
  have hsub_lhs :
      (∑ p₀ ∈ Q, ((p₀ : ℝ) - 1)) * dyadicGoldbachWeight N (2 * K) =
        ∑ p₀ ∈ Q, ((p₀ : ℝ) * dyadicGoldbachWeight N (2 * K) - dyadicGoldbachWeight N (2 * K)) := by
    rw [sum_mul]
    exact sum_congr rfl fun p₀ _ => by ring
  rw [hsub_lhs]
  have hstep :
      ∑ p₀ ∈ Q, ((p₀ : ℝ) * dyadicGoldbachWeight N (2 * K) - dyadicGoldbachWeight N (2 * K)) =
        (∑ p₀ ∈ Q,
          ∑ p₁ ∈ P, ∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ ≠ 2 * K),
            if (p₁ + p₂) % (2 * p₀) = (2 * K) % (2 * p₀)
            then Real.log p₁ * Real.log p₂ else 0) +
        ∑ p₀ ∈ Q, (p₀ : ℝ) * (primitivePrimeSqLayer p₀ N K).re := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p₀ hp₀ => ?_
    have h1 := hsingle p₀ hp₀
    have h2 := hmod_split p₀ hp₀
    linarith
  rw [hstep]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun p₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p₂ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

#print axioms dyadicGoldbach_eq_mod_two_mul_add_primitive_sq_layer
#print axioms im_primitive_prime_sq_layer_eq_zero
#print axioms sum_norm_sq_primitive_prime_sq_layer_eq
#print axioms modGoldbachWeight_le_sum_residue_sq
#print axioms primitive_prime_sq_layer_l2_dominates_mod_mainTerm
#print axioms card_supra_sqrt_prime_divisors_half_diff_le_one
#print axioms sum_supra_sqrt_prime_sq_layers_eq

end
end GaloisForLFunctions.Goldbach.CircleMethod
