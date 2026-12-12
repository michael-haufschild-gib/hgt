import GaloisForLFunctions.LogarithmicChowla.DiscreteFourier

/-!
# Single-target minor-arc `L²` barrier and dual fourth-moment Bessel saving

On any finite frequency set `S` partitioned into major arcs `S.filter P` and minor arcs
`S.filter (¬ P ·)`, bounding the minor-arc contribution at a single target by its `L²` norm
`∑_{r ∈ m} ‖z(r)‖² < Re ∑_{r ∈ M} z(r)² φ(r)` (`‖φ(r)‖ ≤ 1`) forces the major arcs alone to carry
strictly more than half of the total `L²` energy (`minorArc_l2_domination_requires_half_energy`).
For the log-weighted prime exponential sum `S_L(r) = ∑_{p < L} (log p) e(pr/R)` (`L ≤ R`), discrete
Parseval gives `∑_{r < R} ‖S_L(r)‖² = R ∑_{p < L} (log p)²`, so single-target minor-arc `L²`
domination fails at every target `M` whenever
`2 |M| (∑_{p < L} log p)² ≤ R ∑_{p < L} (log p)²` (`primeGridSum_minorArc_l2_obstruction`).

Retaining the additive target phase `e(-Mr/R)` across a set `E ⊆ range R` of targets yields:
* `dyadicGoldbach_eq_grid_fourier`: exact discrete circle-method representation of the dyadic
  log-weighted Goldbach prime-pair count on `ℤ/Rℤ` whenever `4N < R` and `M < R`;
* `sum_norm_sq_minorArc_fourier_le` and `card_dyadicPrimeGrid_minorArc_large_le`: dual discrete
  Parseval converts any uniform minor-arc bound `‖S_{(N, 2N]}(r)‖ ≤ B` into the fourth-moment
  exceptional-target bound `|E| · Δ² ≤ B² ∑_{N < p ≤ 2N} (log p)²`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-! ## Single-target minor-arc `L²` half-energy barrier -/

/-- Any single-target deduction `∑_{r ∈ m} ‖z(r)‖² < Re ∑_{r ∈ M} z(r)² φ(r)` with unit-bounded
target phase `‖φ(r)‖ ≤ 1` forces the major arcs `S.filter P` to carry strictly more than half of
the total `L²` energy on `S`. -/
theorem minorArc_l2_domination_requires_half_energy {ι : Type*} (S : Finset ι)
    (P : ι → Prop) [DecidablePred P] (z φ : ι → ℂ)
    (hφ : ∀ r ∈ S.filter P, ‖φ r‖ ≤ 1)
    (hdom : ∑ r ∈ S.filter (fun r => ¬ P r), ‖z r‖ ^ 2 <
      (∑ r ∈ S.filter P, z r ^ 2 * φ r).re) :
    (1 / 2 : ℝ) * ∑ r ∈ S, ‖z r‖ ^ 2 < ∑ r ∈ S.filter P, ‖z r‖ ^ 2 := by
  have hmaj_le : (∑ r ∈ S.filter P, z r ^ 2 * φ r).re ≤ ∑ r ∈ S.filter P, ‖z r‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun r hr => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (hφ r hr)
  have hsplit : ∑ r ∈ S, ‖z r‖ ^ 2 =
      ∑ r ∈ S.filter P, ‖z r‖ ^ 2 + ∑ r ∈ S.filter (fun r => ¬ P r), ‖z r‖ ^ 2 :=
    (sum_filter_add_sum_filter_not S P (fun r => ‖z r‖ ^ 2)).symm
  linarith only [hdom, hmaj_le, hsplit]

/-- Log-weighted prime exponential sum on the discrete circle `ℤ/Rℤ`. -/
def primeGridSum (R L r : ℕ) : ℂ :=
  ∑ p ∈ (range L).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * r / R)

theorem norm_primeGridSum_le (R L r : ℕ) :
    ‖primeGridSum R L r‖ ≤ ∑ p ∈ (range L).filter Nat.Prime, Real.log p := by
  unfold primeGridSum
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  have hpp : p.Prime := (mem_filter.mp hp).2
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg hlog]

/-- Exact discrete Parseval identity for `primeGridSum` on `range R` (`L ≤ R`). -/
theorem sum_norm_sq_primeGridSum {R L : ℕ} (hR : 0 < R) (hL : L ≤ R) :
    ∑ r ∈ range R, ‖primeGridSum R L r‖ ^ 2 =
      (R : ℝ) * ∑ p ∈ (range L).filter Nat.Prime, (Real.log p) ^ 2 := by
  have hrew : ∀ r : ℕ, primeGridSum R L r =
      ∑ s ∈ range L, (if s.Prime then (Real.log s : ℂ) else 0) * ex ((s : ℝ) * r / R) := by
    intro r
    unfold primeGridSum
    rw [sum_filter]
    exact sum_congr rfl fun s _ => by split_ifs <;> simp
  have hpars := sum_normSq_eq hR hL (fun s => if s.Prime then (Real.log s : ℂ) else 0)
  have hlhs : ∑ r ∈ range R, ‖primeGridSum R L r‖ ^ 2 =
      ∑ r ∈ range R, Complex.normSq
        (∑ s ∈ range L, (if s.Prime then (Real.log s : ℂ) else 0) * ex ((s : ℝ) * r / R)) :=
    sum_congr rfl fun r _ => by rw [hrew r, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ s ∈ range L, Complex.normSq (if s.Prime then (Real.log s : ℂ) else 0) =
      ∑ p ∈ (range L).filter Nat.Prime, (Real.log p) ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.Prime
    · simp only [if_pos hs, Complex.normSq_ofReal, sq]
    · simp only [if_neg hs, Complex.normSq_zero]
  rw [hlhs, hpars, hrhs]

/-- **Single-target minor-arc `L²` obstruction.** Whenever a major-arc subset `filter P ⊆ range R`
satisfies `2 |filter P| (∑_{p < L} log p)² ≤ R ∑_{p < L} (log p)²` (which holds for every major-arc
union of density `≤ (1/2) ∑(log p)² / (∑ log p)² ≍ (log L)/(2L)`), the minor-arc `L²` energy
dominates the major-arc main term at every target `M`. -/
theorem primeGridSum_minorArc_l2_obstruction {R L : ℕ} (hR : 0 < R) (hL : L ≤ R)
    (P : ℕ → Prop) [DecidablePred P]
    (hmeas : 2 * (((range R).filter P).card : ℝ) *
        (∑ p ∈ (range L).filter Nat.Prime, Real.log p) ^ 2 ≤
      (R : ℝ) * ∑ p ∈ (range L).filter Nat.Prime, (Real.log p) ^ 2)
    (M : ℕ) :
    (∑ r ∈ (range R).filter P,
        primeGridSum R L r ^ 2 * ex (-((M : ℝ) * r / R))).re ≤
      ∑ r ∈ (range R).filter (fun r => ¬ P r), ‖primeGridSum R L r‖ ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hhalf := minorArc_l2_domination_requires_half_energy (range R) P
    (primeGridSum R L) (fun r => ex (-((M : ℝ) * r / R)))
    (fun r _ => (norm_ex _).le) hlt
  rw [sum_norm_sq_primeGridSum hR hL] at hhalf
  have hsup : ∑ r ∈ (range R).filter P, ‖primeGridSum R L r‖ ^ 2 ≤
      (((range R).filter P).card : ℝ) *
        (∑ p ∈ (range L).filter Nat.Prime, Real.log p) ^ 2 := by
    calc
      ∑ r ∈ (range R).filter P, ‖primeGridSum R L r‖ ^ 2
        ≤ ∑ _r ∈ (range R).filter P,
            (∑ p ∈ (range L).filter Nat.Prime, Real.log p) ^ 2 :=
          sum_le_sum fun r _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_primeGridSum_le R L r) 2
      _ = (((range R).filter P).card : ℝ) *
            (∑ p ∈ (range L).filter Nat.Prime, Real.log p) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
  linarith only [hhalf, hsup, hmeas]

/-! ## Dyadic discrete circle-method identity and dual fourth-moment Bessel saving -/

/-- Dyadic log-weighted prime exponential sum on `(N, 2N]` at grid frequency `r / R`. -/
def dyadicPrimeGridSum (R N r : ℕ) : ℂ :=
  ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * r / R)

/-- Dyadic log-weighted Goldbach prime-pair count for target `M` with both primes in `(N, 2N]`. -/
def dyadicGoldbachWeight (N M : ℕ) : ℝ :=
  ∑ p₁ ∈ (Ioc N (2 * N)).filter Nat.Prime,
    ∑ p₂ ∈ ((Ioc N (2 * N)).filter Nat.Prime).filter (fun p₂ => p₁ + p₂ = M),
      Real.log p₁ * Real.log p₂

theorem dyadicGoldbachWeight_pos_imp_exists_prime_pair {N M : ℕ}
    (hpos : 0 < dyadicGoldbachWeight N M) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M := by
  unfold dyadicGoldbachWeight at hpos
  obtain ⟨p₁, hp₁, hpos₂⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨p₂, hp₂, _⟩ := exists_ne_zero_of_sum_ne_zero hpos₂
  exact ⟨p₁, p₂, (mem_filter.mp hp₁).2, (mem_filter.mp (mem_filter.mp hp₂).1).2,
    (mem_filter.mp hp₂).2⟩

/-- **Exact discrete circle-method identity.** Whenever `4N < R` and `M < R`, the finite Fourier
transform of `dyadicPrimeGridSum R N r ^ 2` on `range R` recovers `dyadicGoldbachWeight N M`
exactly. -/
theorem dyadicGoldbach_eq_grid_fourier {R N M : ℕ} (hRN : 4 * N < R) (hMR : M < R) :
    (dyadicGoldbachWeight N M : ℂ) =
      (1 / (R : ℂ)) * ∑ r ∈ range R,
        dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R)) := by
  have hR0 : 0 < R := by omega
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set P := (Ioc N (2 * N)).filter Nat.Prime
  have hexp : ∀ r ∈ range R,
      dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R)) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * r / R) := by
    intro r _
    unfold dyadicPrimeGridSum
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p₂ _ => ?_
    have hph : ex ((p₁ : ℝ) * r / R) * ex ((p₂ : ℝ) * r / R) * ex (-((M : ℝ) * r / R)) =
        ex ((((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * r / R) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul]
    calc
      (Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * r / R) *
          ((Real.log p₂ : ℂ) * ex ((p₂ : ℝ) * r / R)) * ex (-((M : ℝ) * r / R))
        = (Real.log p₁ : ℂ) * (Real.log p₂ : ℂ) *
            (ex ((p₁ : ℝ) * r / R) * ex ((p₂ : ℝ) * r / R) * ex (-((M : ℝ) * r / R))) := by ring
      _ = (Real.log p₁ : ℂ) * (Real.log p₂ : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * r / R) := by rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have Dinner : ∀ p₁ ∈ P,
      ∑ r ∈ range R, ∑ p₂ ∈ P,
        ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
          ex ((((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * r / R) =
      (R : ℂ) * ∑ p₂ ∈ P.filter (fun p₂ => p₁ + p₂ = M),
        ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) := by
    intro p₁ hp₁
    rw [sum_comm]
    have hp₁_le : p₁ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
    have hinner2 : ∀ p₂ ∈ P,
        ∑ r ∈ range R,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * r / R) =
        (R : ℂ) * (if p₁ + p₂ = M then ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) else 0) := by
      intro p₂ hp₂
      have hp₂_le : p₂ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₂).1).2
      rw [← mul_sum]
      have hd : |(((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ))| < (R : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      rw [sum_ex_mul_div hR0 hd]
      by_cases heq : p₁ + p₂ = M
      · have hzeq : (((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ)) = 0 := by omega
        rw [if_pos hzeq, if_pos heq, mul_comm]
      · have hzne : (((p₁ + p₂ : ℕ) : ℤ) - (M : ℤ)) ≠ 0 := by omega
        rw [if_neg hzne, if_neg heq, mul_zero, mul_zero]
    rw [sum_congr rfl hinner2, ← mul_sum, ← sum_filter]
  rw [sum_congr rfl Dinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hRc]
  unfold dyadicGoldbachWeight
  push_cast
  rfl

/-- Parseval identity for `dyadicPrimeGridSum` (`2N < R`). -/
theorem sum_norm_sq_dyadicPrimeGridSum {R N : ℕ} (hRN : 2 * N < R) :
    ∑ r ∈ range R, ‖dyadicPrimeGridSum R N r‖ ^ 2 =
      (R : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
  have hR0 : 0 < R := by omega
  have h2N_le : 2 * N + 1 ≤ R := by omega
  set c : ℕ → ℂ := fun s => if N < s ∧ s.Prime then (Real.log s : ℂ) else 0
  have hrew : ∀ r : ℕ, dyadicPrimeGridSum R N r =
      ∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * r / R) := by
    intro r
    unfold dyadicPrimeGridSum
    have hset : (Ioc N (2 * N)).filter Nat.Prime =
        (range (2 * N + 1)).filter (fun s => N < s ∧ s.Prime) := by
      ext s
      simp only [mem_filter, mem_Ioc, mem_range]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨by omega, h1, hp⟩,
        fun ⟨h1, h2, hp⟩ => ⟨⟨h2, by omega⟩, hp⟩⟩
    rw [hset, sum_filter]
    exact sum_congr rfl fun s _ => by dsimp [c]; split_ifs <;> simp
  have hpars := sum_normSq_eq hR0 h2N_le c
  have hlhs : ∑ r ∈ range R, ‖dyadicPrimeGridSum R N r‖ ^ 2 =
      ∑ r ∈ range R, Complex.normSq (∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * r / R)) :=
    sum_congr rfl fun r _ => by rw [hrew r, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ s ∈ range (2 * N + 1), Complex.normSq (c s) =
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
    have hset : (Ioc N (2 * N)).filter Nat.Prime =
        (range (2 * N + 1)).filter (fun s => N < s ∧ s.Prime) := by
      ext s
      simp only [mem_filter, mem_Ioc, mem_range]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨by omega, h1, hp⟩,
        fun ⟨h1, h2, hp⟩ => ⟨⟨h2, by omega⟩, hp⟩⟩
    rw [hset, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    dsimp [c]
    by_cases hs : N < s ∧ s.Prime
    · simp only [if_pos hs, Complex.normSq_ofReal, sq]
    · simp only [if_neg hs, Complex.normSq_zero]
  rw [hlhs, hpars, hrhs]

/-- **Dual fourth-moment Bessel inequality.** Summing the squared minor-arc Fourier transform over
any set `E ⊆ range R` of targets saves `1 / R` via dual discrete Parseval. -/
theorem sum_norm_sq_minorArc_fourier_le {R : ℕ} (hR : 0 < R) (z : ℕ → ℂ)
    (Q : ℕ → Prop) [DecidablePred Q] {E : Finset ℕ} (hE : E ⊆ range R) :
    ∑ M ∈ E, ‖(1 / (R : ℂ)) *
        ∑ r ∈ (range R).filter Q, z r ^ 2 * ex (-((M : ℝ) * r / R))‖ ^ 2 ≤
      (1 / (R : ℝ)) * ∑ r ∈ (range R).filter Q, ‖z r‖ ^ 4 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set c : ℕ → ℂ := fun r =>
    if Q r then (starRingEnd ℂ) (z r ^ 2) / (R : ℂ) else 0
  have hconj : ∀ M : ℕ,
      ‖(1 / (R : ℂ)) * ∑ r ∈ (range R).filter Q, z r ^ 2 * ex (-((M : ℝ) * r / R))‖ ^ 2 =
        Complex.normSq (∑ r ∈ range R, c r * ex ((r : ℝ) * M / R)) := by
    intro M
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_conj]
    congr 1
    rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    dsimp [c]
    by_cases hq : Q r
    · simp only [hq, ↓reduceIte, map_mul, conj_ex]
      have hex_eq : ex (- -((M : ℝ) * r / R)) = ex ((r : ℝ) * M / R) := by
        congr 1
        ring
      rw [hex_eq]
      ring
    · simp only [hq, ↓reduceIte, zero_mul]
  calc
    ∑ M ∈ E, ‖(1 / (R : ℂ)) *
        ∑ r ∈ (range R).filter Q, z r ^ 2 * ex (-((M : ℝ) * r / R))‖ ^ 2
      ≤ ∑ M ∈ range R, ‖(1 / (R : ℂ)) *
          ∑ r ∈ (range R).filter Q, z r ^ 2 * ex (-((M : ℝ) * r / R))‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)
    _ = ∑ M ∈ range R, Complex.normSq (∑ r ∈ range R, c r * ex ((r : ℝ) * M / R)) :=
        sum_congr rfl fun M _ => hconj M
    _ = (R : ℝ) * ∑ r ∈ range R, Complex.normSq (c r) := sum_normSq_eq hR le_rfl c
    _ = (1 / (R : ℝ)) * ∑ r ∈ (range R).filter Q, ‖z r‖ ^ 4 := by
        rw [sum_filter]
        have hterm : ∀ r ∈ range R, Complex.normSq (c r) =
            (if Q r then ‖z r‖ ^ 4 else 0) / (R : ℝ) ^ 2 := by
          intro r _
          dsimp [c]
          by_cases hq : Q r
          · simp only [hq, ↓reduceIte, Complex.normSq_eq_norm_sq, norm_div,
              RingHomIsometric.norm_map, norm_pow, Complex.norm_natCast, div_pow]
            ring
          · simp only [hq, ↓reduceIte, Complex.normSq_zero, zero_div]
        rw [sum_congr rfl hterm, ← sum_div]
        generalize (∑ r ∈ range R, if Q r then ‖z r‖ ^ 4 else 0) = S
        rw [sq, ← div_div, mul_div_cancel₀ _ hRr.ne', one_div, div_eq_inv_mul]

/-- **Fourth-moment exceptional-target bound.** For `2N < R`, any minor-arc set `filter Q ⊆ range R`
on which `‖dyadicPrimeGridSum R N r‖ ≤ B`, and any set `E ⊆ range R` of targets whose minor-arc
transform has norm at least `Δ > 0`,
`|E| · Δ² ≤ B² ∑_{N < p ≤ 2N, p prime} (log p)²`. -/
theorem card_dyadicPrimeGrid_minorArc_large_le {R N : ℕ} (hRN : 2 * N < R)
    (Q : ℕ → Prop) [DecidablePred Q] {B Δ : ℝ} (_hB0 : 0 ≤ B) (hΔ0 : 0 ≤ Δ)
    (hsup : ∀ r ∈ (range R).filter Q, ‖dyadicPrimeGridSum R N r‖ ≤ B)
    {E : Finset ℕ} (hE : E ⊆ range R)
    (hlarge : ∀ M ∈ E, Δ ≤ ‖(1 / (R : ℂ)) *
      ∑ r ∈ (range R).filter Q, dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R))‖) :
    (E.card : ℝ) * Δ ^ 2 ≤ B ^ 2 * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
  have hR0 : 0 < R := by omega
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  calc
    (E.card : ℝ) * Δ ^ 2
      = ∑ _M ∈ E, Δ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ M ∈ E, ‖(1 / (R : ℂ)) *
          ∑ r ∈ (range R).filter Q, dyadicPrimeGridSum R N r ^ 2 * ex (-((M : ℝ) * r / R))‖ ^ 2 :=
        sum_le_sum fun M hM => pow_le_pow_left₀ hΔ0 (hlarge M hM) 2
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ (range R).filter Q, ‖dyadicPrimeGridSum R N r‖ ^ 4 :=
        sum_norm_sq_minorArc_fourier_le hR0 (dyadicPrimeGridSum R N) Q hE
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ (range R).filter Q, B ^ 2 * ‖dyadicPrimeGridSum R N r‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by positivity)
        have hr2 : ‖dyadicPrimeGridSum R N r‖ ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hsup r hr) 2
        calc
          ‖dyadicPrimeGridSum R N r‖ ^ 4
            = ‖dyadicPrimeGridSum R N r‖ ^ 2 * ‖dyadicPrimeGridSum R N r‖ ^ 2 := by ring
          _ ≤ B ^ 2 * ‖dyadicPrimeGridSum R N r‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ range R, B ^ 2 * ‖dyadicPrimeGridSum R N r‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset Q (range R))
            (fun _ _ _ => mul_nonneg (sq_nonneg B) (sq_nonneg _)))
          (by positivity)
    _ = B ^ 2 * ((1 / (R : ℝ)) * ∑ r ∈ range R, ‖dyadicPrimeGridSum R N r‖ ^ 2) := by
        rw [← mul_sum]
        ring
    _ = B ^ 2 * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
        rw [sum_norm_sq_dyadicPrimeGridSum hRN, one_div, inv_mul_cancel_left₀ hRr.ne']

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.minorArc_l2_domination_requires_half_energy
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_primeGridSum
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.primeGridSum_minorArc_l2_obstruction
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicGoldbach_eq_grid_fourier
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_minorArc_fourier_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.card_dyadicPrimeGrid_minorArc_large_le
