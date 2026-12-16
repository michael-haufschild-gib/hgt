import GaloisForLFunctions.goldbach.CircleMethod.MinorArcL2Obstruction
import GaloisForLFunctions.goldbach.Parity.OneSidedDivisorMinorant

/-!
# Bilinear Major-Arc Energy-Share Law, Exact `4 π_I` Composite-Nonpositive Sparsity Bound, Dual Alignment Barrier, and Asymmetric Bessel Bridge

`MinorArcL2Obstruction` showed that in the symmetric circle method `S_N(r)²`, unphased minor-arc
`L²` bounds fail at every single target unless the major arcs carry strictly more than `1 / 2` of
all Parseval energy. A natural cross-route bypass correlates the prime exponential sum `û(r)`
against the Fourier transform `v̂(r)` of an asymmetric **composite-nonpositive prime minorant**
`v : ℕ → ℝ` (`v(n) ≤ 0` on composites in `(N, 2 N]`, `∑_{n ∈ (N, 2 N]} v(n) > 0`), such as Selberg
sieve weights, short one-sided divisor minorants, or `Parity.cubicRoughBuchstabWeight N z`.

This module establishes the universal bilinear energy laws, optimal composite-nonpositive sparsity
inequality, cosine-alignment obstruction, and phase-retained Bessel bridge governing asymmetric
circle-method correlations:

1. **Bilinear discrete Parseval & `α_u + α_v > 1` major-arc energy-share law
   (`sum_norm_sq_gridFourier_eq`, `sum_gridFourier_mul_conj_eq`,
   `bilinear_minorArc_cs_lt_majorArc_imp_energy_share_gt_one`):**
   On `ℤ / R ℤ` (`R > 0`), if single-target minor-arc Cauchy–Schwarz
   `(1 / R) √((∑_{r ∉ M} ‖û(r)‖²) (∑_{r ∉ M} ‖v̂(r)‖²))` is strictly smaller than
   `‖(1 / R) ∑_{r ∈ M} û(r) v̂(r) e(-M r / R)‖`, then both `u` and `v` have positive `ℓ²` energy on
   `range R` and their major-arc Parseval energy shares satisfy `1 < α_u + α_v`.

2. **Asymptotically exact `4 π_I` `ℓ¹`-to-`ℓ²` sparsity bound for arbitrary composite-nonpositive
   positive-mean minorants (`sq_sum_abs_lt_four_mul_card_primes_sq_of_composite_nonpos`,
   `composite_nonpos_witness_l1_sq_ratio`, `majorArc_energy_share_composite_nonpos_lt`):**
   Every real weight `v` on any finite set `I ⊆ ℕ` with `v(n) ≤ 0` on composites in `I` and
   `0 < ∑_{n ∈ I} v(n)` satisfies `(∑_{n ∈ I} |v(n)|)² < 4 · #(I.filter Nat.Prime) · ∑_{n ∈ I} v(n)²`,
   with constant `4` asymptotically attained by the two-level family `v_θ` (`1` on primes,
   `-θ P / K` on composites) as `K / P → ∞` and `θ → 1⁻`. Consequently, on `ℤ / R ℤ`, every
   composite-nonpositive positive-mean minorant supported on `I ⊆ range R` has major-arc Parseval
   energy share `< 4 |M| · #(I.filter Nat.Prime) / R`.

3. **Physical-vs-Fourier cosine-alignment barrier (`norm_inner_le_major_cs_add_minor_cs`,
   `norm_inner_le_two_mul_sqrt_majorShare_of_minor_cs_le`):**
   Even on large major-arc unions (such as polynomial major arcs where `α_u → η < 1 / 4`), any pair
   `(u, v)` whose minor-arc Cauchy–Schwarz bound does not exceed the major-arc transform at a target
   `M` must satisfy `‖∑_{n < R} u(n) conj(v(n))‖ ≤ 2 √((∑_{r ∈ M} ‖û(r)‖²) / R) √(∑_{n < R} ‖v(n)‖²)`
   (i.e. cosine alignment `≤ 2 √α_u`).

4. **Phase-retained asymmetric bilinear Bessel exceptional-set law & Buchstab–semiprime splitting
   (`sum_norm_sq_bilinear_minorArc_fourier_eq`, `card_bilinear_minorArc_large_le`,
   `buchstabGridSum_eq_unweightedPrime_sub_narrowSemiprime`,
   `sum_norm_sq_narrowSemiprimeGridSum_eq`):**
   Retaining `e(-M r / R)` yields the exact dual `L²` identity
   `∑_{M < R} ‖(1 / R) ∑_{r ∈ m} û(r) v̂(r) e(-M r / R)‖² = (1 / R) ∑_{r ∈ m} ‖û(r)‖² ‖v̂(r)‖²`
   and exceptional-set bound `#E · Δ² ≤ B² ∑_{n < R} ‖v(n)‖²` whenever `‖û(r)‖ ≤ B` on `m`. On
   `(N, 2 N]` (`2 N < z³`, `z ≤ ⌊√(2 N)⌋ + 1`), the Buchstab exponential sum splits identically as
   `buchstabGridSum R N z r = unweightedPrimeGridSum R N r - narrowSemiprimeGridSum R N z r`, where
   `narrowSemiprimeGridSum` has exact Parseval energy
   `R · #((Ioc N (2 N)).filter (IsNarrowShellSemiprime N z))`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.Goldbach.Parity
open scoped BigOperators Classical ComplexConjugate

noncomputable section
set_option autoImplicit false

/-! ## Elementary Finite Cauchy–Schwarz Helpers -/

private lemma sq_sum_mul_le_sum_sq_mul_sum_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  let B : ℝ := ∑ i ∈ s, b i ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hb0 : ∀ i ∈ s, b i = 0 := by
      intro i hi
      have hsq0 : ∀ j ∈ s, b j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j))).mp hB0.symm
      exact sq_eq_zero_iff.mp (hsq0 i hi)
    have hsum0 : ∑ i ∈ s, a i * b i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, mul_zero]
    rw [hsum0, ← hB0]
    norm_num
  · let t : ℝ := (∑ i ∈ s, a i * b i) / B
    have hquad_nn : 0 ≤ ∑ i ∈ s, (a i - t * b i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexpand :
        ∑ i ∈ s, (a i - t * b i) ^ 2 =
          (∑ i ∈ s, a i ^ 2) - 2 * t * (∑ i ∈ s, a i * b i) + t ^ 2 * B := by
      have hpt : ∀ i ∈ s, (a i - t * b i) ^ 2 =
          a i ^ 2 - 2 * t * (a i * b i) + t ^ 2 * b i ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hmulB := mul_nonneg hquad_nn hB_pos.le
    rw [hexpand] at hmulB
    have halg :
        ((∑ i ∈ s, a i ^ 2) - 2 * t * (∑ i ∈ s, a i * b i) + t ^ 2 * B) * B =
          (∑ i ∈ s, a i ^ 2) * B - (∑ i ∈ s, a i * b i) ^ 2 := by
      dsimp only [t]
      field_simp [hB_pos.ne']
      ring
    linarith only [hmulB, halg]

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (a i))]
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (sq_sum_mul_le_sum_sq_mul_sum_sq s a b)

/-! ## Part I: Bilinear Discrete Parseval and the `α_u + α_v > 1` Energy-Share Law -/

/-- General discrete grid Fourier transform on `ℤ / R ℤ` of a sequence `w : ℕ → ℂ` supported on
`range R`. -/
def gridFourier (R : ℕ) (w : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ n ∈ range R, w n * ex ((n : ℝ) * r / R)

/-- **Exact discrete Parseval identity** for `gridFourier R u` (`0 < R`). -/
theorem sum_norm_sq_gridFourier_eq {R : ℕ} (hR : 0 < R) (u : ℕ → ℂ) :
    ∑ r ∈ range R, ‖gridFourier R u r‖ ^ 2 = (R : ℝ) * ∑ n ∈ range R, ‖u n‖ ^ 2 := by
  have hpars := sum_normSq_eq hR le_rfl u
  have hlhs : ∑ r ∈ range R, ‖gridFourier R u r‖ ^ 2 =
      ∑ r ∈ range R, Complex.normSq (∑ n ∈ range R, u n * ex ((n : ℝ) * r / R)) :=
    Finset.sum_congr rfl fun r _ => by rw [gridFourier, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ n ∈ range R, Complex.normSq (u n) = ∑ n ∈ range R, ‖u n‖ ^ 2 :=
    Finset.sum_congr rfl fun n _ => Complex.normSq_eq_norm_sq (u n)
  rw [hlhs, hpars, hrhs]

/-- **Exact bilinear discrete Parseval / Plancherel inner-product identity** on `ℤ / R ℤ`. -/
theorem sum_gridFourier_mul_conj_eq {R : ℕ} (hR : 0 < R) (u v : ℕ → ℂ) :
    ∑ r ∈ range R, gridFourier R u r * conj (gridFourier R v r) =
      (R : ℂ) * ∑ n ∈ range R, u n * conj (v n) := by
  have hexp : ∀ r ∈ range R,
      gridFourier R u r * conj (gridFourier R v r) =
        ∑ n₁ ∈ range R, ∑ n₂ ∈ range R,
          (u n₁ * conj (v n₂)) * ex ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * r / R) := by
    intro r _
    unfold gridFourier
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul, conj_ex]
    have hph : ex ((n₁ : ℝ) * r / R) * ex (-((n₂ : ℝ) * r / R)) =
        ex ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * r / R) := by
      rw [← ex_add]
      congr 1
      push_cast
      ring
    calc
      (u n₁ * ex ((n₁ : ℝ) * r / R)) * (conj (v n₂) * ex (-((n₂ : ℝ) * r / R)))
        = (u n₁ * conj (v n₂)) * (ex ((n₁ : ℝ) * r / R) * ex (-((n₂ : ℝ) * r / R))) := by ring
      _ = (u n₁ * conj (v n₂)) * ex ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * r / R) := by rw [hph]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hrow : ∀ n₁ ∈ range R,
      ∑ r ∈ range R, ∑ n₂ ∈ range R,
        (u n₁ * conj (v n₂)) * ex ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * r / R) =
      (R : ℂ) * (u n₁ * conj (v n₁)) := by
    intro n₁ hn₁
    rw [Finset.sum_comm]
    have hn₁_lt : n₁ < R := mem_range.mp hn₁
    have hcol : ∀ n₂ ∈ range R,
        ∑ r ∈ range R, (u n₁ * conj (v n₂)) * ex ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * r / R) =
          if n₂ = n₁ then (R : ℂ) * (u n₁ * conj (v n₁)) else 0 := by
      intro n₂ hn₂
      have hn₂_lt : n₂ < R := mem_range.mp hn₂
      rw [← Finset.mul_sum]
      have hd : |((n₁ : ℤ) - (n₂ : ℤ))| < (R : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [sum_ex_mul_div hR hd]
      by_cases heq : n₂ = n₁
      · subst heq
        rw [sub_self, if_pos rfl, if_pos rfl, mul_comm]
      · have hzne : (n₁ : ℤ) - (n₂ : ℤ) ≠ 0 := by omega
        rw [if_neg hzne, if_neg heq, mul_zero]
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (range R) n₁, if_pos hn₁]
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]

/-- Major-arc `L¹`/`L²` Cauchy–Schwarz bound for any bilinear Fourier transform. -/
theorem norm_bilinear_majorArc_le_cs {R : ℕ} (hR : 0 < R) (u v : ℕ → ℂ)
    (P : ℕ → Prop) [DecidablePred P] (M : ℕ) :
    ‖(1 / (R : ℂ)) * ∑ r ∈ (range R).filter P,
        gridFourier R u r * gridFourier R v r * ex (-((M : ℝ) * r / R))‖ ≤
      (1 / (R : ℝ)) *
        Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) *
        Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R v r‖ ^ 2) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ r ∈ (range R).filter P,
      ‖gridFourier R u r * gridFourier R v r * ex (-((M : ℝ) * r / R))‖ =
        ‖gridFourier R u r‖ * ‖gridFourier R v r‖ := by
    intro r _
    rw [norm_mul, norm_mul, norm_ex, mul_one]
  rw [Finset.sum_congr rfl hpt]
  exact sum_mul_le_sqrt_mul_sqrt ((range R).filter P)
    (fun r => ‖gridFourier R u r‖) (fun r => ‖gridFourier R v r‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

/-- **Universal bilinear `α_u + α_v > 1` major-arc energy-share law:**
if at even one target `M`, the minor-arc Cauchy–Schwarz bound for `(u, v)` is strictly smaller than
the major-arc transform magnitude, then both `u` and `v` have strictly positive `ℓ²` energy on
`range R` and the sum of their major-arc Parseval energy shares exceeds `1`. -/
theorem bilinear_minorArc_cs_lt_majorArc_imp_energy_share_gt_one
    {R : ℕ} (hR : 0 < R) (u v : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] {M : ℕ}
    (hdom :
      (1 / (R : ℝ)) *
          Real.sqrt (∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R u r‖ ^ 2) *
          Real.sqrt (∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R v r‖ ^ 2) <
        ‖(1 / (R : ℂ)) * ∑ r ∈ (range R).filter P,
            gridFourier R u r * gridFourier R v r * ex (-((M : ℝ) * r / R))‖) :
    0 < (∑ n ∈ range R, ‖u n‖ ^ 2) ∧
    0 < (∑ n ∈ range R, ‖v n‖ ^ 2) ∧
    1 < (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) /
          ((R : ℝ) * ∑ n ∈ range R, ‖u n‖ ^ 2) +
        (∑ r ∈ (range R).filter P, ‖gridFourier R v r‖ ^ 2) /
          ((R : ℝ) * ∑ n ∈ range R, ‖v n‖ ^ 2) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  let Eu_tot : ℝ := ∑ n ∈ range R, ‖u n‖ ^ 2
  let Ev_tot : ℝ := ∑ n ∈ range R, ‖v n‖ ^ 2
  let Eu_maj : ℝ := ∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2
  let Ev_maj : ℝ := ∑ r ∈ (range R).filter P, ‖gridFourier R v r‖ ^ 2
  let Eu_min : ℝ := ∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R u r‖ ^ 2
  let Ev_min : ℝ := ∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R v r‖ ^ 2
  have hEu_maj_nn : 0 ≤ Eu_maj := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEv_maj_nn : 0 ≤ Ev_maj := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEu_min_nn : 0 ≤ Eu_min := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEv_min_nn : 0 ≤ Ev_min := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit_u : Eu_maj + Eu_min = (R : ℝ) * Eu_tot := by
    dsimp only [Eu_maj, Eu_min, Eu_tot]
    rw [Finset.sum_filter_add_sum_filter_not, sum_norm_sq_gridFourier_eq hR u]
  have hsplit_v : Ev_maj + Ev_min = (R : ℝ) * Ev_tot := by
    dsimp only [Ev_maj, Ev_min, Ev_tot]
    rw [Finset.sum_filter_add_sum_filter_not, sum_norm_sq_gridFourier_eq hR v]
  have hcs_lt :
      (1 / (R : ℝ)) * Real.sqrt Eu_min * Real.sqrt Ev_min <
        (1 / (R : ℝ)) * Real.sqrt Eu_maj * Real.sqrt Ev_maj :=
    hdom.trans_le (norm_bilinear_majorArc_le_cs hR u v P M)
  have hsqrt_lt : Real.sqrt Eu_min * Real.sqrt Ev_min < Real.sqrt Eu_maj * Real.sqrt Ev_maj := by
    have hm := mul_lt_mul_of_pos_left hcs_lt hRr
    have h1 : (R : ℝ) * ((1 / (R : ℝ)) * Real.sqrt Eu_min * Real.sqrt Ev_min) =
        Real.sqrt Eu_min * Real.sqrt Ev_min := by field_simp [hRr.ne']
    have h2 : (R : ℝ) * ((1 / (R : ℝ)) * Real.sqrt Eu_maj * Real.sqrt Ev_maj) =
        Real.sqrt Eu_maj * Real.sqrt Ev_maj := by field_simp [hRr.ne']
    linarith only [hm, h1, h2]
  have hprod_lt : Eu_min * Ev_min < Eu_maj * Ev_maj := by
    have hsq := mul_self_lt_mul_self (by positivity) hsqrt_lt
    have hl : (Real.sqrt Eu_min * Real.sqrt Ev_min) * (Real.sqrt Eu_min * Real.sqrt Ev_min) =
        Eu_min * Ev_min := by
      calc
        (Real.sqrt Eu_min * Real.sqrt Ev_min) * (Real.sqrt Eu_min * Real.sqrt Ev_min)
          = (Real.sqrt Eu_min * Real.sqrt Eu_min) * (Real.sqrt Ev_min * Real.sqrt Ev_min) := by ring
        _ = Eu_min * Ev_min := by
            rw [Real.mul_self_sqrt hEu_min_nn, Real.mul_self_sqrt hEv_min_nn]
    have hr : (Real.sqrt Eu_maj * Real.sqrt Ev_maj) * (Real.sqrt Eu_maj * Real.sqrt Ev_maj) =
        Eu_maj * Ev_maj := by
      calc
        (Real.sqrt Eu_maj * Real.sqrt Ev_maj) * (Real.sqrt Eu_maj * Real.sqrt Ev_maj)
          = (Real.sqrt Eu_maj * Real.sqrt Eu_maj) * (Real.sqrt Ev_maj * Real.sqrt Ev_maj) := by ring
        _ = Eu_maj * Ev_maj := by
            rw [Real.mul_self_sqrt hEu_maj_nn, Real.mul_self_sqrt hEv_maj_nn]
    linarith only [hsq, hl, hr]
  have hEu_maj_pos : 0 < Eu_maj := by
    by_contra hle
    have hz : Eu_maj = 0 := le_antisymm (not_lt.mp hle) hEu_maj_nn
    rw [hz, zero_mul] at hprod_lt
    linarith [mul_nonneg hEu_min_nn hEv_min_nn]
  have hEv_maj_pos : 0 < Ev_maj := by
    by_contra hle
    have hz : Ev_maj = 0 := le_antisymm (not_lt.mp hle) hEv_maj_nn
    rw [hz, mul_zero] at hprod_lt
    linarith [mul_nonneg hEu_min_nn hEv_min_nn]
  have hEu_tot_pos : 0 < Eu_tot := by
    have hRE : 0 < (R : ℝ) * Eu_tot := by linarith only [hsplit_u, hEu_maj_pos, hEu_min_nn]
    exact (mul_pos_iff_of_pos_left hRr).mp hRE
  have hEv_tot_pos : 0 < Ev_tot := by
    have hRE : 0 < (R : ℝ) * Ev_tot := by linarith only [hsplit_v, hEv_maj_pos, hEv_min_nn]
    exact (mul_pos_iff_of_pos_left hRr).mp hRE
  refine ⟨hEu_tot_pos, hEv_tot_pos, ?_⟩
  have hmin_eq_u : Eu_min = (R : ℝ) * Eu_tot - Eu_maj := by linarith only [hsplit_u]
  have hmin_eq_v : Ev_min = (R : ℝ) * Ev_tot - Ev_maj := by linarith only [hsplit_v]
  rw [hmin_eq_u, hmin_eq_v] at hprod_lt
  have hcross : ((R : ℝ) * Eu_tot) * ((R : ℝ) * Ev_tot) <
      Eu_maj * ((R : ℝ) * Ev_tot) + Ev_maj * ((R : ℝ) * Eu_tot) := by
    nlinarith only [hprod_lt]
  have hden_pos : 0 < ((R : ℝ) * Eu_tot) * ((R : ℝ) * Ev_tot) := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), lt_div_iff₀ hden_pos, one_mul]
  exact hcross

/-! ## Part II: Asymptotically Exact `4 π_I` Sparsity Theorem for Composite-Nonpositive Minorants -/

/-- **Universal `4 π_I` `ℓ¹`-to-`ℓ²` sparsity inequality for composite-nonpositive positive-mean
minorants:** for every finite set `I ⊆ ℕ` and every `v : ℕ → ℝ` satisfying `v(n) ≤ 0` on
composites in `I` and `0 < ∑_{n ∈ I} v(n)`,
`(∑_{n ∈ I} |v(n)|)² < 4 · #(I.filter Nat.Prime) · ∑_{n ∈ I} v(n)²`. -/
theorem sq_sum_abs_lt_four_mul_card_primes_sq_of_composite_nonpos
    (I : Finset ℕ) (v : ℕ → ℝ)
    (hcomp : ∀ n ∈ I, ¬ n.Prime → v n ≤ 0)
    (hmean : 0 < ∑ n ∈ I, v n) :
    (∑ n ∈ I, |v n|) ^ 2 <
      4 * (((I.filter Nat.Prime).card : ℝ)) * (∑ n ∈ I, v n ^ 2) := by
  let Ip : Finset ℕ := I.filter Nat.Prime
  let Ic : Finset ℕ := I.filter (fun n => ¬ n.Prime)
  let P_plus : ℝ := ∑ p ∈ Ip, max (v p) 0
  let P_minus : ℝ := ∑ p ∈ Ip, max (-v p) 0
  let C_comp : ℝ := ∑ n ∈ Ic, (-v n)
  have hP_minus_nn : 0 ≤ P_minus := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hC_nn : 0 ≤ C_comp := Finset.sum_nonneg fun n hn => by
    have hnc : ¬ n.Prime := (mem_filter.mp hn).2
    have hmem : n ∈ I := (mem_filter.mp hn).1
    linarith [hcomp n hmem hnc]
  have hval_split : ∑ n ∈ I, v n = P_plus - P_minus - C_comp := by
    have h1 : ∑ n ∈ I, v n = (∑ p ∈ Ip, v p) + (∑ n ∈ Ic, v n) :=
      (Finset.sum_filter_add_sum_filter_not I Nat.Prime v).symm
    have hp_id : ∀ x : ℝ, x = max x 0 - max (-x) 0 := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith only [hx])]; ring
      · rw [max_eq_right hx, max_eq_left (by linarith only [hx])]; ring
    have hp_sum : ∑ p ∈ Ip, v p = P_plus - P_minus := by
      dsimp only [P_plus, P_minus]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => hp_id (v p)
    have hc_sum : ∑ n ∈ Ic, v n = -C_comp := by
      dsimp only [C_comp]
      rw [Finset.sum_neg_distrib, neg_neg]
    linarith only [h1, hp_sum, hc_sum]
  have hP_plus_gt : P_minus + C_comp < P_plus := by linarith only [hmean, hval_split]
  have hP_plus_pos : 0 < P_plus := by linarith only [hP_plus_gt, hP_minus_nn, hC_nn]
  have habs_split : ∑ n ∈ I, |v n| = P_plus + P_minus + C_comp := by
    have h1 : ∑ n ∈ I, |v n| = (∑ p ∈ Ip, |v p|) + (∑ n ∈ Ic, |v n|) :=
      (Finset.sum_filter_add_sum_filter_not I Nat.Prime (fun n => |v n|)).symm
    have hp_abs : ∀ x : ℝ, |x| = max x 0 + max (-x) 0 := fun x => by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith only [hx]), add_zero]
      · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (by linarith only [hx]), zero_add]
    have hp_sum : ∑ p ∈ Ip, |v p| = P_plus + P_minus := by
      dsimp only [P_plus, P_minus]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => hp_abs (v p)
    have hc_sum : ∑ n ∈ Ic, |v n| = C_comp := by
      dsimp only [C_comp]
      refine Finset.sum_congr rfl fun n hn => ?_
      exact abs_of_nonpos (hcomp n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    linarith only [h1, hp_sum, hc_sum]
  have habs_lt : ∑ n ∈ I, |v n| < 2 * P_plus := by linarith only [habs_split, hP_plus_gt]
  have habs_nn : 0 ≤ ∑ n ∈ I, |v n| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq_lt : (∑ n ∈ I, |v n|) ^ 2 < 4 * P_plus ^ 2 := by
    have hm := mul_self_lt_mul_self habs_nn habs_lt
    nlinarith only [hm]
  have hcs_prime : P_plus ^ 2 ≤ (Ip.card : ℝ) * ∑ p ∈ Ip, (max (v p) 0) ^ 2 := by
    have h1 := sq_sum_mul_le_sum_sq_mul_sum_sq Ip (fun _ => (1 : ℝ)) (fun p => max (v p) 0)
    have hones : ∑ _p ∈ Ip, (1 : ℝ) ^ 2 = (Ip.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hmul1 : ∑ p ∈ Ip, (1 : ℝ) * max (v p) 0 = P_plus := by
      dsimp only [P_plus]; simp
    rw [hones, hmul1] at h1
    exact h1
  have hmax_le_sq : ∑ p ∈ Ip, (max (v p) 0) ^ 2 ≤ ∑ n ∈ I, v n ^ 2 := by
    have hpt : ∑ p ∈ Ip, (max (v p) 0) ^ 2 ≤ ∑ p ∈ Ip, v p ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      rcases le_total 0 (v p) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h]; positivity
    exact hpt.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime I) (fun _ _ _ => sq_nonneg _))
  have hP_sq_le : P_plus ^ 2 ≤ (Ip.card : ℝ) * ∑ n ∈ I, v n ^ 2 :=
    hcs_prime.trans (mul_le_mul_of_nonneg_left hmax_le_sq (Nat.cast_nonneg _))
  linarith only [hsq_lt, hP_sq_le]

/-- **Asymptotic sharpness witness for the constant `4`:**
on any finite set `I ⊆ ℕ` containing `P ≥ 1` primes and `K ≥ 1` composites, for every `θ ∈ (0, 1)`,
the two-level weight `v_θ(n) = 1` (`n` prime) and `v_θ(n) = -θ P / K` (`n` composite) is
nonpositive on composites, has positive mean `(1 - θ) P > 0`, and achieves
`(∑_{n ∈ I} |v_θ(n)|)² = ((1 + θ)² / (1 + θ² P / K)) · P · ∑_{n ∈ I} v_θ(n)²` (approaching `4 P`
as `K / P → ∞` and `θ → 1⁻`). -/
theorem composite_nonpos_witness_l1_sq_ratio
    (I : Finset ℕ)
    (hP : 1 ≤ (I.filter Nat.Prime).card)
    (hK : 1 ≤ (I.filter (fun n => ¬ n.Prime)).card)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let P : ℝ := ((I.filter Nat.Prime).card : ℝ)
    let K : ℝ := ((I.filter (fun n => ¬ n.Prime)).card : ℝ)
    let v : ℕ → ℝ := fun n => if n.Prime then 1 else -(θ * P / K)
    (∀ n ∈ I, ¬ n.Prime → v n ≤ 0) ∧
    0 < ∑ n ∈ I, v n ∧
    (∑ n ∈ I, |v n|) ^ 2 =
      ((1 + θ) ^ 2 / (1 + θ ^ 2 * P / K)) * P * (∑ n ∈ I, v n ^ 2) := by
  intro P K v
  have hP_pos : 0 < P := by dsimp only [P]; exact_mod_cast hP
  have hK_pos : 0 < K := by dsimp only [K]; exact_mod_cast hK
  have hcomp_le : ∀ n ∈ I, ¬ n.Prime → v n ≤ 0 := by
    intro n _ hnp
    dsimp only [v]
    rw [if_neg hnp]
    have hpos : 0 < θ * P / K := by positivity
    linarith only [hpos]
  have hsum_v : ∑ n ∈ I, v n = (1 - θ) * P := by
    rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime v]
    have hp : ∑ n ∈ I.filter Nat.Prime, v n = P := by
      have h1 : ∀ n ∈ I.filter Nat.Prime, v n = 1 := fun n hn => by
        dsimp only [v]; rw [if_pos (mem_filter.mp hn).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : ∑ n ∈ I.filter (fun n => ¬ n.Prime), v n = -(θ * P) := by
      have h1 : ∀ n ∈ I.filter (fun n => ¬ n.Prime), v n = -(θ * P / K) := fun n hn => by
        dsimp only [v]; rw [if_neg (mem_filter.mp hn).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      dsimp only [K]
      field_simp [hK_pos.ne']
    rw [hp, hc]
    ring
  have hsum_abs : ∑ n ∈ I, |v n| = (1 + θ) * P := by
    rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime (fun n => |v n|)]
    have hp : ∑ n ∈ I.filter Nat.Prime, |v n| = P := by
      have h1 : ∀ n ∈ I.filter Nat.Prime, |v n| = 1 := fun n hn => by
        dsimp only [v]; rw [if_pos (mem_filter.mp hn).2, abs_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : ∑ n ∈ I.filter (fun n => ¬ n.Prime), |v n| = θ * P := by
      have h1 : ∀ n ∈ I.filter (fun n => ¬ n.Prime), |v n| = θ * P / K := fun n hn => by
        dsimp only [v]
        rw [if_neg (mem_filter.mp hn).2, abs_neg, abs_of_pos (by positivity)]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      dsimp only [K]
      field_simp [hK_pos.ne']
    rw [hp, hc]
    ring
  have hsum_sq : ∑ n ∈ I, v n ^ 2 = P * (1 + θ ^ 2 * P / K) := by
    rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime (fun n => v n ^ 2)]
    have hp : ∑ n ∈ I.filter Nat.Prime, v n ^ 2 = P := by
      have h1 : ∀ n ∈ I.filter Nat.Prime, v n ^ 2 = 1 := fun n hn => by
        dsimp only [v]; rw [if_pos (mem_filter.mp hn).2, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : ∑ n ∈ I.filter (fun n => ¬ n.Prime), v n ^ 2 = K * (θ * P / K) ^ 2 := by
      have h1 : ∀ n ∈ I.filter (fun n => ¬ n.Prime), v n ^ 2 = (θ * P / K) ^ 2 := fun n hn => by
        dsimp only [v]; rw [if_neg (mem_filter.mp hn).2, neg_sq]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hp, hc]
    field_simp [hK_pos.ne']
    ring
  refine ⟨hcomp_le, ?_, ?_⟩
  · rw [hsum_v]
    exact mul_pos (sub_pos.mpr hθ1) hP_pos
  · rw [hsum_abs, hsum_sq]
    have hden_pos : 0 < 1 + θ ^ 2 * P / K := by positivity
    field_simp [hden_pos.ne']
    ring

/-- **Major-arc Parseval energy-share bound for arbitrary composite-nonpositive minorants:**
for any `I ⊆ range R` (`0 < R`), any `v : ℕ → ℝ` supported on `I` with `v ≤ 0` on composites in `I`
and `0 < ∑_{n ∈ I} v(n)`, and any nonempty major-arc set `(range R).filter P`,
`(∑_{r ∈ M} ‖v̂_R(r)‖²) / (R ∑_{n ∈ I} v(n)²) < 4 |M| · #(I.filter Nat.Prime) / R`. -/
theorem majorArc_energy_share_composite_nonpos_lt
    {R : ℕ} (hR : 0 < R) {I : Finset ℕ} (hIR : I ⊆ range R)
    (v : ℕ → ℝ) (hsupp : ∀ n ∉ I, v n = 0)
    (hcomp : ∀ n ∈ I, ¬ n.Prime → v n ≤ 0)
    (hmean : 0 < ∑ n ∈ I, v n)
    (P : ℕ → Prop) [DecidablePred P] (hP_ne : ((range R).filter P).Nonempty) :
    (∑ r ∈ (range R).filter P, ‖gridFourier R (fun n => (v n : ℂ)) r‖ ^ 2) /
        ((R : ℝ) * ∑ n ∈ I, v n ^ 2) <
      (4 * (((range R).filter P).card : ℝ) * (((I.filter Nat.Prime).card : ℝ))) / (R : ℝ) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hspars := sq_sum_abs_lt_four_mul_card_primes_sq_of_composite_nonpos I v hcomp hmean
  have hsq_pos : 0 < ∑ n ∈ I, v n ^ 2 := by
    by_contra hle
    have hz : ∑ n ∈ I, v n ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hz, mul_zero] at hspars
    linarith [sq_nonneg (∑ n ∈ I, |v n|)]
  have hfour_le : ∀ r : ℕ, ‖gridFourier R (fun n => (v n : ℂ)) r‖ ≤ ∑ n ∈ I, |v n| := by
    intro r
    unfold gridFourier
    have hsub : ∑ n ∈ range R, (v n : ℂ) * ex ((n : ℝ) * r / R) =
        ∑ n ∈ I, (v n : ℂ) * ex ((n : ℝ) * r / R) := by
      refine (Finset.sum_subset hIR fun n _ hnI => ?_).symm
      rw [hsupp n hnI, Complex.ofReal_zero, zero_mul]
    rw [hsub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hmaj_le :
      ∑ r ∈ (range R).filter P, ‖gridFourier R (fun n => (v n : ℂ)) r‖ ^ 2 ≤
        (((range R).filter P).card : ℝ) * (∑ n ∈ I, |v n|) ^ 2 := by
    calc
      ∑ r ∈ (range R).filter P, ‖gridFourier R (fun n => (v n : ℂ)) r‖ ^ 2
        ≤ ∑ _r ∈ (range R).filter P, (∑ n ∈ I, |v n|) ^ 2 :=
          Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hfour_le r) 2
      _ = (((range R).filter P).card : ℝ) * (∑ n ∈ I, |v n|) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (((range R).filter P).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP_ne
  have hmaj_lt :
      ∑ r ∈ (range R).filter P, ‖gridFourier R (fun n => (v n : ℂ)) r‖ ^ 2 <
        (4 * (((range R).filter P).card : ℝ) * (((I.filter Nat.Prime).card : ℝ))) *
          (∑ n ∈ I, v n ^ 2) := by
    have hm := mul_lt_mul_of_pos_left hspars hcard_pos
    linarith [hmaj_le, hm,
      show (((range R).filter P).card : ℝ) *
          (4 * (((I.filter Nat.Prime).card : ℝ)) * (∑ n ∈ I, v n ^ 2)) =
        (4 * (((range R).filter P).card : ℝ) * (((I.filter Nat.Prime).card : ℝ))) *
          (∑ n ∈ I, v n ^ 2) by ring]
  rw [div_lt_div_iff₀ (mul_pos hRr hsq_pos) hRr]
  nlinarith only [hmaj_lt, hRr]

/-! ## Part III: Physical-vs-Fourier Cosine-Alignment Barrier on Large Major-Arc Unions -/

/-- **Physical-vs-Fourier bilinear Cauchy–Schwarz decomposition:**
on `ℤ / R ℤ` (`0 < R`), the physical inner product `‖∑_{n < R} u(n) conj(v(n))‖` is bounded above
by the sum of the major-arc and minor-arc Cauchy–Schwarz norms. -/
theorem norm_inner_le_major_cs_add_minor_cs
    {R : ℕ} (hR : 0 < R) (u v : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] :
    ‖∑ n ∈ range R, u n * conj (v n)‖ ≤
      (1 / (R : ℝ)) *
        Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) *
        Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R v r‖ ^ 2) +
      (1 / (R : ℝ)) *
        Real.sqrt (∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R u r‖ ^ 2) *
        Real.sqrt (∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R v r‖ ^ 2) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hid : ∑ n ∈ range R, u n * conj (v n) =
      (1 / (R : ℂ)) * (∑ r ∈ (range R).filter P, gridFourier R u r * conj (gridFourier R v r)) +
      (1 / (R : ℂ)) *
        (∑ r ∈ (range R).filter (fun r => ¬ P r), gridFourier R u r * conj (gridFourier R v r)) := by
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not,
      sum_gridFourier_mul_conj_eq hR u v, one_div, inv_mul_cancel_left₀ hRc]
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    have hpt : ∀ r ∈ (range R).filter P,
        ‖gridFourier R u r * conj (gridFourier R v r)‖ =
          ‖gridFourier R u r‖ * ‖gridFourier R v r‖ := fun r _ => by
      rw [norm_mul, RCLike.norm_conj]
    rw [Finset.sum_congr rfl hpt]
    exact sum_mul_le_sqrt_mul_sqrt _ _ _ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  · rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    have hpt : ∀ r ∈ (range R).filter (fun r => ¬ P r),
        ‖gridFourier R u r * conj (gridFourier R v r)‖ =
          ‖gridFourier R u r‖ * ‖gridFourier R v r‖ := fun r _ => by
      rw [norm_mul, RCLike.norm_conj]
    rw [Finset.sum_congr rfl hpt]
    exact sum_mul_le_sqrt_mul_sqrt _ _ _ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

/-- **Cosine-alignment `2 √α_u` barrier on arbitrary major-arc unions:**
whenever the minor-arc Cauchy–Schwarz bound for `(u, v)` is at most the major-arc transform
magnitude at any target `M`,
`‖∑_{n < R} u(n) conj(v(n))‖ ≤ 2 √((∑_{r ∈ M} ‖û_R(r)‖²) / R) √(∑_{n < R} ‖v(n)‖²)`. -/
theorem norm_inner_le_two_mul_sqrt_majorShare_of_minor_cs_le
    {R : ℕ} (hR : 0 < R) (u v : ℕ → ℂ) (P : ℕ → Prop) [DecidablePred P] {M : ℕ}
    (hle :
      (1 / (R : ℝ)) *
          Real.sqrt (∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R u r‖ ^ 2) *
          Real.sqrt (∑ r ∈ (range R).filter (fun r => ¬ P r), ‖gridFourier R v r‖ ^ 2) ≤
        ‖(1 / (R : ℂ)) * ∑ r ∈ (range R).filter P,
            gridFourier R u r * gridFourier R v r * ex (-((M : ℝ) * r / R))‖) :
    ‖∑ n ∈ range R, u n * conj (v n)‖ ≤
      2 * Real.sqrt ((∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) / (R : ℝ)) *
        Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 := norm_inner_le_major_cs_add_minor_cs hR u v P
  have h2 := hle.trans (norm_bilinear_majorArc_le_cs hR u v P M)
  have hsum_le :
      ‖∑ n ∈ range R, u n * conj (v n)‖ ≤
        2 * ((1 / (R : ℝ)) *
          Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) *
          Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R v r‖ ^ 2)) := by
    linarith only [h1, h2]
  refine hsum_le.trans ?_
  have hv_le :
      Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R v r‖ ^ 2) ≤
        Real.sqrt (R : ℝ) * Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2) := by
    rw [← Real.sqrt_mul hRr.le, ← sum_norm_sq_gridFourier_eq hR v]
    exact Real.sqrt_le_sqrt
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset P (range R)) (fun _ _ _ => sq_nonneg _))
  have hfactor :
      2 * ((1 / (R : ℝ)) *
          Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) *
          (Real.sqrt (R : ℝ) * Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2))) =
        2 * Real.sqrt ((∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) / (R : ℝ)) *
          Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2) := by
    rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsqrtR_ne : Real.sqrt (R : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hRr).ne'
    have hR_sq : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) := Real.mul_self_sqrt hRr.le
    calc
      2 * ((1 / (R : ℝ)) *
          Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) *
          (Real.sqrt (R : ℝ) * Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2)))
        = 2 * ((Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) * Real.sqrt (R : ℝ)) /
            (Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ))) *
          Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2) := by
          rw [hR_sq]
          ring
      _ = 2 * (Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) / Real.sqrt (R : ℝ)) *
            Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2) := by
          rw [mul_div_mul_right _ _ hsqrtR_ne]
  calc
    2 * ((1 / (R : ℝ)) *
        Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) *
        Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R v r‖ ^ 2))
      ≤ 2 * ((1 / (R : ℝ)) *
          Real.sqrt (∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) *
          (Real.sqrt (R : ℝ) * Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hv_le (by positivity)) zero_le_two
    _ = 2 * Real.sqrt ((∑ r ∈ (range R).filter P, ‖gridFourier R u r‖ ^ 2) / (R : ℝ)) *
          Real.sqrt (∑ n ∈ range R, ‖v n‖ ^ 2) := hfactor

/-! ## Part IV: Asymmetric Bilinear Bessel Exceptional-Set Law & Buchstab–Semiprime Bridge -/

/-- **Exact phase-retained asymmetric bilinear dual Parseval identity:**
for any `R > 0`, `z w : ℕ → ℂ`, and minor-arc predicate `Q`,
`∑_{M < R} ‖(1 / R) ∑_{r ∈ filter Q} z(r) w(r) e(-M r / R)‖² = (1 / R) ∑_{r ∈ filter Q} ‖z(r)‖² ‖w(r)‖²`. -/
theorem sum_norm_sq_bilinear_minorArc_fourier_eq
    {R : ℕ} (hR : 0 < R) (z w : ℕ → ℂ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ M ∈ range R,
        ‖(1 / (R : ℂ)) *
          ∑ r ∈ (range R).filter Q, z r * w r * ex (-((M : ℝ) * r / R))‖ ^ 2 =
      (1 / (R : ℝ)) * ∑ r ∈ (range R).filter Q, ‖z r‖ ^ 2 * ‖w r‖ ^ 2 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  let c : ℕ → ℂ := fun r => if Q r then conj (z r * w r) / (R : ℂ) else 0
  have hconj : ∀ M : ℕ,
      ‖(1 / (R : ℂ)) * ∑ r ∈ (range R).filter Q, z r * w r * ex (-((M : ℝ) * r / R))‖ ^ 2 =
        Complex.normSq (∑ r ∈ range R, c r * ex ((r : ℝ) * M / R)) := by
    intro M
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_conj]
    congr 1
    rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [c]
    by_cases hq : Q r
    · simp only [hq, ↓reduceIte, map_mul, conj_ex]
      have hex_eq : ex (- -((M : ℝ) * r / R)) = ex ((r : ℝ) * M / R) := by
        congr 1; ring
      rw [hex_eq]
      ring
    · simp only [hq, ↓reduceIte, zero_mul]
  calc
    ∑ M ∈ range R,
        ‖(1 / (R : ℂ)) * ∑ r ∈ (range R).filter Q, z r * w r * ex (-((M : ℝ) * r / R))‖ ^ 2
      = ∑ M ∈ range R, Complex.normSq (∑ r ∈ range R, c r * ex ((r : ℝ) * M / R)) :=
        Finset.sum_congr rfl fun M _ => hconj M
    _ = (R : ℝ) * ∑ r ∈ range R, Complex.normSq (c r) := sum_normSq_eq hR le_rfl c
    _ = (1 / (R : ℝ)) * ∑ r ∈ (range R).filter Q, ‖z r‖ ^ 2 * ‖w r‖ ^ 2 := by
        rw [Finset.sum_filter]
        have hterm : ∀ r ∈ range R, Complex.normSq (c r) =
            (if Q r then ‖z r‖ ^ 2 * ‖w r‖ ^ 2 else 0) / (R : ℝ) ^ 2 := by
          intro r _
          dsimp only [c]
          by_cases hq : Q r
          · simp only [hq, ↓reduceIte, Complex.normSq_eq_norm_sq, norm_div, RCLike.norm_conj,
              norm_mul, Complex.norm_natCast, div_pow, mul_pow]
          · simp only [hq, ↓reduceIte, Complex.normSq_zero, zero_div]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        generalize (∑ r ∈ range R, if Q r then ‖z r‖ ^ 2 * ‖w r‖ ^ 2 else 0) = S
        rw [sq, ← div_div, mul_div_cancel₀ _ hRr.ne', one_div, div_eq_inv_mul]

/-- **Phase-retained asymmetric bilinear exceptional-target bound:**
whenever `‖û_R(r)‖ ≤ B` across the minor arcs `(range R).filter Q`, any target subset `E ⊆ range R`
with bilinear minor-arc transform `≥ Δ > 0` satisfies `#E · Δ² ≤ B² ∑_{n < R} ‖v(n)‖²`. -/
theorem card_bilinear_minorArc_large_le
    {R : ℕ} (hR : 0 < R) (u v : ℕ → ℂ) (Q : ℕ → Prop) [DecidablePred Q]
    {B Δ : ℝ} (_hB0 : 0 ≤ B) (hΔ0 : 0 ≤ Δ)
    (hsup : ∀ r ∈ (range R).filter Q, ‖gridFourier R u r‖ ≤ B)
    {E : Finset ℕ} (hE : E ⊆ range R)
    (hlarge : ∀ M ∈ E, Δ ≤
      ‖(1 / (R : ℂ)) *
        ∑ r ∈ (range R).filter Q,
          gridFourier R u r * gridFourier R v r * ex (-((M : ℝ) * r / R))‖) :
    (E.card : ℝ) * Δ ^ 2 ≤ B ^ 2 * ∑ n ∈ range R, ‖v n‖ ^ 2 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  calc
    (E.card : ℝ) * Δ ^ 2
      = ∑ _M ∈ E, Δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ M ∈ E,
          ‖(1 / (R : ℂ)) *
            ∑ r ∈ (range R).filter Q,
              gridFourier R u r * gridFourier R v r * ex (-((M : ℝ) * r / R))‖ ^ 2 :=
        Finset.sum_le_sum fun M hM => pow_le_pow_left₀ hΔ0 (hlarge M hM) 2
    _ ≤ ∑ M ∈ range R,
          ‖(1 / (R : ℂ)) *
            ∑ r ∈ (range R).filter Q,
              gridFourier R u r * gridFourier R v r * ex (-((M : ℝ) * r / R))‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)
    _ = (1 / (R : ℝ)) *
          ∑ r ∈ (range R).filter Q, ‖gridFourier R u r‖ ^ 2 * ‖gridFourier R v r‖ ^ 2 :=
        sum_norm_sq_bilinear_minorArc_fourier_eq hR (gridFourier R u) (gridFourier R v) Q
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ (range R).filter Q, B ^ 2 * ‖gridFourier R v r‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hsup r hr) 2) (sq_nonneg _)
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ range R, B ^ 2 * ‖gridFourier R v r‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset Q (range R))
            (fun _ _ _ => mul_nonneg (sq_nonneg B) (sq_nonneg _)))
          (by positivity)
    _ = B ^ 2 * ((1 / (R : ℝ)) * ∑ r ∈ range R, ‖gridFourier R v r‖ ^ 2) := by
        rw [← Finset.mul_sum]; ring
    _ = B ^ 2 * ∑ n ∈ range R, ‖v n‖ ^ 2 := by
        rw [sum_norm_sq_gridFourier_eq hR v, one_div, inv_mul_cancel_left₀ hRr.ne']

/-- Dyadic unweighted prime exponential sum on `(N, 2 N]` at grid frequency `r / R`. -/
def unweightedPrimeGridSum (R N r : ℕ) : ℂ :=
  ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, ex ((p : ℝ) * r / R)

/-- Dyadic narrow-shell semiprime exponential sum on `(N, 2 N]` (`n = q₁ q₂` with primes
`z ≤ q₁ < q₂ ≤ ⌊√(2 N)⌋`) at grid frequency `r / R`. -/
def narrowSemiprimeGridSum (R N z r : ℕ) : ℂ :=
  ∑ n ∈ (Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z), ex ((n : ℝ) * r / R)

/-- Dyadic cubic-rough Buchstab prime-minorant exponential sum on `(N, 2 N]` at frequency `r / R`. -/
def buchstabGridSum (R N z r : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2 * N), (cubicRoughBuchstabWeight N z n : ℂ) * ex ((n : ℝ) * r / R)

/-- **Exact Buchstab–semiprime circle-method Fourier decomposition:**
whenever `1 ≤ N`, `z ≤ Nat.sqrt (2 * N) + 1`, and `2 * N < z ^ 3`, `buchstabGridSum` decomposes
identically at every frequency `r` into `unweightedPrimeGridSum` minus the balanced Type-II
narrow-shell semiprime exponential sum `narrowSemiprimeGridSum`. -/
theorem buchstabGridSum_eq_unweightedPrime_sub_narrowSemiprime
    {N z : ℕ} (hN : 1 ≤ N) (hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3)
    (R r : ℕ) :
    buchstabGridSum R N z r = unweightedPrimeGridSum R N r - narrowSemiprimeGridSum R N z r := by
  unfold buchstabGridSum unweightedPrimeGridSum narrowSemiprimeGridSum
  have hpt : ∀ n ∈ Ioc N (2 * N),
      (cubicRoughBuchstabWeight N z n : ℂ) * ex ((n : ℝ) * r / R) =
        (if n.Prime then ex ((n : ℝ) * r / R) else 0) -
          (if IsNarrowShellSemiprime N z n then ex ((n : ℝ) * r / R) else 0) := by
    intro n hn
    rcases mem_Ioc.mp hn with ⟨hlo, hhi⟩
    rw [cubicRoughBuchstabWeight_eq hN hz_hi hz_cube hlo hhi]
    push_cast
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]

/-- **Exact discrete Parseval identity for `narrowSemiprimeGridSum`** (`2 N < R`). -/
theorem sum_norm_sq_narrowSemiprimeGridSum_eq {R N z : ℕ} (hRN : 2 * N < R) :
    ∑ r ∈ range R, ‖narrowSemiprimeGridSum R N z r‖ ^ 2 =
      (R : ℝ) * (((Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)).card : ℝ) := by
  have hR0 : 0 < R := by omega
  let S : Finset ℕ := (Ioc N (2 * N)).filter (IsNarrowShellSemiprime N z)
  have hSR : S ⊆ range R := by
    intro n hn
    have hhi : n ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hn).1).2
    exact mem_range.mpr (by omega)
  let w : ℕ → ℂ := fun n => if n ∈ S then 1 else 0
  have hrew : ∀ r : ℕ, narrowSemiprimeGridSum R N z r = gridFourier R w r := by
    intro r
    unfold narrowSemiprimeGridSum gridFourier
    dsimp only [w]
    rw [← Finset.sum_filter]
    have hfilt : (range R).filter (fun n => n ∈ S) = S :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hSR)
    rw [hfilt]
    exact Finset.sum_congr rfl fun _ _ => (one_mul _).symm
  simp_rw [hrew, sum_norm_sq_gridFourier_eq hR0 w]
  congr 1
  have hpt : ∀ n ∈ range R, ‖w n‖ ^ 2 = if n ∈ S then (1 : ℝ) else 0 := by
    intro n _
    dsimp only [w]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  have hfilt : (range R).filter (fun n => n ∈ S) = S :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hSR)
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_gridFourier_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_gridFourier_mul_conj_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.bilinear_minorArc_cs_lt_majorArc_imp_energy_share_gt_one
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sq_sum_abs_lt_four_mul_card_primes_sq_of_composite_nonpos
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.composite_nonpos_witness_l1_sq_ratio
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.majorArc_energy_share_composite_nonpos_lt
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.norm_inner_le_major_cs_add_minor_cs
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.norm_inner_le_two_mul_sqrt_majorShare_of_minor_cs_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_bilinear_minorArc_fourier_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.card_bilinear_minorArc_large_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.buchstabGridSum_eq_unweightedPrime_sub_narrowSemiprime
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_narrowSemiprimeGridSum_eq
