import GaloisForLFunctions.goldbach.ModularProductRectangleDecomposition
import GaloisForLFunctions.goldbach.Dilation.CoherentDispersionCancellation
import GaloisForLFunctions.RHTower.TotientMulMoebius
import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic

/-!
# Multi-Fibre Prime-Dilation Row-Density Asymptotic and Subpower Divisor-Tail Bound

For positive integers `D, p, q, h, y ≥ 1`, this module bridges the unrestricted modular
product-rectangle density `modularProductRectangleDensity` to the multi-fibre prime-dilation row
density `β_h(D, p; y)` and proves the quantitative row-density asymptotic together with the
uniform subpower negative divisor-moment bound `σ_{-3/4}(D) ≤ exp(18 (log(2 D))^{1/4})`:

1. **Multi-fibre rectangle-density identification and strict amplification**
   (`modularProductRectangleDensity_mul_eq_rowDensity`, `dilationRowDensityReal_coe_one`,
   `sigmaNegOne_ge_one_add_inv`):
   - `(p h y) * modularProductRectangleDensity ⟨p h y, _⟩ A = β_h(D, p; y)` whenever
     `gcd(A, p h y) = gcd(D, y)`;
   - `((A_1^ℝ(p, q) : ℂ)) = dilationRowDensityBase p q`, and for `2 ≤ p, q`,
     `((A_1^ℝ(p, q) : ℂ)) = ((dilationRowDensityReal 1 p q : ℝ) : ℂ)`;
   - for `D ≥ 2`, `σ_{-1}(D) ≥ 1 + 1 / D > 1`.

2. **Universal totient-ratio factorization and quantitative masked row-density asymptotic**
   (`totient_div_mul_eq_moebius_coprime_sum`, `abs_sum_rowDensity_sub_mainTerm_le`,
   `tendsto_unitFibreRowDensity_mean`, `tendsto_unpuncturedRowDensity_one_mean`):
   - for `m, t ≥ 1`, `φ(m t) / (m t) = (φ(m) / m) ∑_{d ∣ t, gcd(d, m) = 1} μ(d) / d`;
   - for `D ≥ 1`, distinct primes `p ≠ q` with `p ∤ D`, `q ∤ D`, `h ∈ {1, p, q, p q}`, and `Y ≥ 1`,
     `|∑_{1 ≤ y ≤ Y, gcd(y, q h) = 1} β_h(D, p; y) - Y σ_{-1}(D) A_h^ℝ(p, q)|
       ≤ 12 τ(D) (1 + log(2 Y))`;
   - specializing `D = 1` gives the unit-fibre mean limit `A_h^ℝ(p, q)`, whereas omitting
     `gcd(y, q) = 1` at `h = 1` inflates the row mean to `((q + 1) / q) σ_{-1}(D) A_1^ℝ(p, q)`.

3. **Uniform subpower divisor-moment bound** (`sigmaNegThreeQuarters_le_exp_fourth_root_log`):
   for every `D ≥ 1`, `σ_{-3/4}(D) ≤ exp(18 (log(2 D))^{1/4})`.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius Classical
open GaloisForLFunctions.Goldbach

noncomputable section
set_option autoImplicit false

/-! ## §1. Multi-Fibre Row Density, Negative Divisor Moments, and Base Constants -/

/-- Multi-fibre prime-dilation row density
`β_h(D, p; y) = ∑_{g ∣ gcd(D, y)} φ(p h y / g) / (p h y / g)`. -/
def dilationRowDensityTerm (D p h y : ℕ) : ℝ :=
  ∑ g ∈ (Nat.gcd D y).divisors,
    (Nat.totient (p * h * y / g) : ℝ) / ((p * h * y / g : ℕ) : ℝ)

/-- Inverse-first divisor moment `σ_{-1}(D) = ∑_{m ∣ D} 1 / m`. -/
def sigmaNegOne (D : ℕ) : ℝ :=
  ∑ m ∈ D.divisors, 1 / (m : ℝ)

/-- Negative `3 / 4` divisor moment `σ_{-3/4}(D) = ∑_{m ∣ D} m^{-3/4}`. -/
def sigmaNegThreeQuarters (D : ℕ) : ℝ :=
  ∑ m ∈ D.divisors, (m : ℝ) ^ (-(3 / 4 : ℝ))

/-- Real base row-density constant
`A_1^ℝ(p, q) = (6 / π^2) (p / (p + 1)) (q / (q + 1))`. -/
def dilationRowDensityBaseReal (p q : ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)) * ((q : ℝ) / ((q : ℝ) + 1))

/-- Real masked prime-dilation row-density constant `A_h^ℝ(p, q)`. -/
def dilationRowDensityReal (h p q : ℕ) : ℝ :=
  dilationRowDensityBaseReal p q *
    (if p ∣ h then 1 - 1 / (p : ℝ) else 1) *
    (if q ∣ h then 1 - 1 / (q : ℝ) else 1)

/-- Scaling `modularProductRectangleDensity` at modulus `M = p h y` by `p h y` recovers
`dilationRowDensityTerm D p h y` whenever `gcd(A, p h y) = gcd(D, y)`. -/
theorem modularProductRectangleDensity_mul_eq_rowDensity
    {p h y : ℕ} (hp : 0 < p) (hh : 0 < h) (hy : 0 < y) {A D : ℕ}
    (hgcd : Nat.gcd A (p * h * y) = Nat.gcd D y) :
    ((p * h * y : ℕ) : ℝ) *
        modularProductRectangleDensity ⟨p * h * y, Nat.mul_pos (Nat.mul_pos hp hh) hy⟩ A =
      dilationRowDensityTerm D p h y := by
  have hM_pos : 0 < p * h * y := Nat.mul_pos (Nat.mul_pos hp hh) hy
  have hM_ne : ((p * h * y : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  unfold modularProductRectangleDensity dilationRowDensityTerm
  rw [Finset.mul_sum]
  have hcancel :
      (∑ g : ModularProductDivisor ⟨p * h * y, hM_pos⟩ A,
          ((p * h * y : ℕ) : ℝ) *
            ((Nat.totient (modularProductReducedModulus ⟨p * h * y, hM_pos⟩ A g : ℕ) : ℝ) /
              ((⟨p * h * y, hM_pos⟩ : ℕ+) *
                (modularProductReducedModulus ⟨p * h * y, hM_pos⟩ A g : ℝ)))) =
        ∑ g : ModularProductDivisor ⟨p * h * y, hM_pos⟩ A,
          (Nat.totient (p * h * y / g.val) : ℝ) / ((p * h * y / g.val : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    change ((p * h * y : ℕ) : ℝ) *
        ((Nat.totient (p * h * y / g.val) : ℝ) /
          (((p * h * y : ℕ) : ℝ) * ((p * h * y / g.val : ℕ) : ℝ))) = _
    exact mul_div_mul_left _ _ hM_ne
  rw [hcancel, Finset.univ_eq_attach,
    Finset.sum_attach ((Nat.gcd (p * h * y) A).divisors)
      (fun g : ℕ => (Nat.totient (p * h * y / g) : ℝ) / ((p * h * y / g : ℕ) : ℝ)),
    Nat.gcd_comm (p * h * y) A, hgcd]

/-- Casting `dilationRowDensityBaseReal p q` to `ℂ` matches `dilationRowDensityBase p q`. -/
theorem dilationRowDensityBaseReal_coe (p q : ℕ) :
    ((dilationRowDensityBaseReal p q : ℝ) : ℂ) = dilationRowDensityBase p q := by
  unfold dilationRowDensityBaseReal dilationRowDensityBase
  rw [riemannZeta_two, one_div_div]
  push_cast
  ring

/-- For `p, q ≥ 2`, `dilationRowDensityReal 1 p q = dilationRowDensityBaseReal p q` and its cast to
`ℂ` equals `dilationRowDensityBase p q`. -/
theorem dilationRowDensityReal_coe_one {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((dilationRowDensityReal 1 p q : ℝ) : ℂ) = dilationRowDensityBase p q := by
  have hnp : ¬ p ∣ 1 := fun h => by
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  have hnq : ¬ q ∣ 1 := fun h => by
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  unfold dilationRowDensityReal
  rw [if_neg hnp, if_neg hnq, mul_one, mul_one]
  exact dilationRowDensityBaseReal_coe p q

/-- Strict multi-fibre amplification: for every `D ≥ 2`, `σ_{-1}(D) ≥ 1 + 1 / D`. -/
theorem sigmaNegOne_ge_one_add_inv {D : ℕ} (hD : 2 ≤ D) :
    1 + 1 / (D : ℝ) ≤ sigmaNegOne D := by
  unfold sigmaNegOne
  have hne : (1 : ℕ) ≠ D := by omega
  have hsub : ({1, D} : Finset ℕ) ⊆ D.divisors := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self D (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [Finset.sum_pair hne] at hle
  simpa using hle

/-! ## §2. Universal Totient-Ratio Factorization -/

/-- **Universal totient-ratio factorization:** for all `m, t ≥ 1`,
`φ(m t) / (m t) = (φ(m) / m) ∑_{d ∣ t, gcd(d, m) = 1} μ(d) / d`. -/
theorem totient_div_mul_eq_moebius_coprime_sum {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    (Nat.totient (m * t) : ℝ) / ((m * t : ℕ) : ℝ) =
      ((Nat.totient m : ℝ) / (m : ℝ)) *
        ∑ d ∈ t.divisors.filter (fun d => d.Coprime m), (μ d : ℝ) / (d : ℝ) := by
  have hm0 : 0 < m := hm
  have ht0 : 0 < t := ht
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht0.ne'
  have hZ := GaloisForLFunctions.RHTower.TotientMulMoebius.totient_mul_eq m hm0 t
  have hR : ((m * t).totient : ℝ) =
      (m.totient : ℝ) *
        ∑ d ∈ t.divisors.filter (fun d => d.Coprime m),
          (μ d : ℝ) * ((t / d : ℕ) : ℝ) := by
    have hcast : (((m * t).totient : ℤ) : ℝ) =
        (((m.totient : ℤ) * GaloisForLFunctions.RHTower.TotientMulMoebius.H m t : ℤ) : ℝ) :=
      congrArg (fun z : ℤ => (z : ℝ)) hZ
    unfold GaloisForLFunctions.RHTower.TotientMulMoebius.H at hcast
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] using hcast
  have hdiv_sum :
      (∑ d ∈ t.divisors.filter (fun d => d.Coprime m), (μ d : ℝ) * ((t / d : ℕ) : ℝ)) =
        (t : ℝ) * ∑ d ∈ t.divisors.filter (fun d => d.Coprime m), (μ d : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem : d ∈ t.divisors := (Finset.mem_filter.mp hd).1
    have hd_dvd : d ∣ t := Nat.dvd_of_mem_divisors hd_mem
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd_mem).ne'
    have htd : ((t / d : ℕ) : ℝ) = (t : ℝ) / (d : ℝ) := by
      apply (eq_div_iff hd_ne).mpr
      exact_mod_cast Nat.div_mul_cancel hd_dvd
    rw [htd]
    ring
  rw [hR, hdiv_sum, Nat.cast_mul]
  have hcancel :
      (m.totient : ℝ) * ((t : ℝ) * ∑ d ∈ t.divisors.filter (fun d => d.Coprime m), (μ d : ℝ) / (d : ℝ)) /
          ((m : ℝ) * (t : ℝ)) =
        ((m.totient : ℝ) / (m : ℝ)) *
          ∑ d ∈ t.divisors.filter (fun d => d.Coprime m), (μ d : ℝ) / (d : ℝ) := by
    rw [show (m.totient : ℝ) * ((t : ℝ) * ∑ d ∈ t.divisors.filter (fun d => d.Coprime m), (μ d : ℝ) / (d : ℝ)) =
        (t : ℝ) * ((m.totient : ℝ) * ∑ d ∈ t.divisors.filter (fun d => d.Coprime m), (μ d : ℝ) / (d : ℝ)) by ring,
      show (m : ℝ) * (t : ℝ) = (t : ℝ) * (m : ℝ) by ring,
      mul_div_mul_left _ _ htR, mul_div_right_comm]
  exact hcancel

/-! ## §3. Elementary Analytic and Coprime Möbius Series Helpers -/

private lemma abs_moebius_real_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.exp (1 / 2 : ℝ))
    have hr : (Real.exp (1 / 2 : ℝ))⁻¹ * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
      rw [mul_comm (2 : ℝ), ← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
    linarith [hm, hr]
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log hexp_pos h2

private lemma sum_inv_Icc_le_one_add_log {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ d ∈ Finset.Icc 1 Y, 1 / (d : ℝ) ≤ 1 + Real.log (Y : ℝ) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp [Real.log_one]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
      have hratio : - (1 / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
        apply (eq_div_iff hne).mpr
        push_cast
        ring
      rw [hratio] at hexp
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
      rw [Real.log_exp, Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      linarith
    linarith

private lemma sum_inv_Icc_le_one_add_log_two_mul {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ d ∈ Finset.Icc 1 Y, 1 / (d : ℝ) ≤ 1 + Real.log (2 * (Y : ℝ)) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hlog : Real.log (Y : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
    Real.log_le_log hY_pos (by linarith)
  linarith [sum_inv_Icc_le_one_add_log hY]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hu : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.sqrt x ≤ Real.exp (Real.sqrt x) := by
    linarith [Real.add_one_le_exp (Real.sqrt x)]
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    simpa only [Real.log_exp] using Real.log_le_log hu h1
  have h3 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt hx.le, Real.log_pow]
    ring
  linarith

/-- If `|S Y - Y * M| ≤ C * (1 + log(2 Y))` for all `Y ≥ 1`, then `(1 / Y) * S Y → M`. -/
private lemma tendsto_div_of_abs_sub_le_mul_log {S : ℕ → ℝ} {M C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ Y : ℕ, 1 ≤ Y → |S Y - (Y : ℝ) * M| ≤ C * (1 + Real.log (2 * (Y : ℝ)))) :
    Filter.Tendsto (fun Y : ℕ => (1 / (Y : ℝ)) * S Y) Filter.atTop (nhds M) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := ((5 * (C + 1)) / ε) ^ 2 + 1
  refine ⟨Nat.ceil B + 1, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := by omega
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hBY : B < (Y : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hNY : ((Nat.ceil B + 1 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    push_cast at hNY
    linarith
  have hsq_lt : ((5 * (C + 1)) / ε) ^ 2 < (Y : ℝ) := by
    dsimp only [B] at hBY
    linarith
  have hnum_pos : 0 < (5 * (C + 1)) / ε := div_pos (by positivity) hε
  have hsqrt_gt : (5 * (C + 1)) / ε < Real.sqrt (Y : ℝ) :=
    (Real.lt_sqrt hnum_pos.le).mpr hsq_lt
  have hsqrt_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYR_pos
  have h5_lt : (5 * (C + 1)) / Real.sqrt (Y : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrt_pos]
    have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  have h2Y_le : Real.sqrt (2 * (Y : ℝ)) ≤ 2 * Real.sqrt (Y : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (Y : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt hYR_pos.le]
    nlinarith
  have hlog_le : 1 + Real.log (2 * (Y : ℝ)) ≤ 5 * Real.sqrt (Y : ℝ) := by
    have hl := log_le_two_mul_sqrt (by positivity : 0 < 2 * (Y : ℝ))
    have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hY1)
    linarith
  have hquot_le : (1 + Real.log (2 * (Y : ℝ))) / (Y : ℝ) ≤ 5 / Real.sqrt (Y : ℝ) := by
    calc
      (1 + Real.log (2 * (Y : ℝ))) / (Y : ℝ)
        ≤ (5 * Real.sqrt (Y : ℝ)) / (Y : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hYR_pos.le
      _ = 5 / Real.sqrt (Y : ℝ) := by
          rw [← Real.sq_sqrt hYR_pos.le, sq, mul_div_mul_right _ _ hsqrt_pos.ne']
  rw [Real.dist_eq]
  have hdiff : (1 / (Y : ℝ)) * S Y - M = (S Y - (Y : ℝ) * M) / (Y : ℝ) := by
    have hne : (Y : ℝ) ≠ 0 := hYR_pos.ne'
    rw [sub_div, mul_div_cancel_left₀ M hne, one_div, inv_mul_eq_div]
  rw [hdiff, abs_div, abs_of_pos hYR_pos]
  calc
    |S Y - (Y : ℝ) * M| / (Y : ℝ)
      ≤ (C * (1 + Real.log (2 * (Y : ℝ)))) / (Y : ℝ) :=
        div_le_div_of_nonneg_right (hbound Y hY1) hYR_pos.le
    _ = C * ((1 + Real.log (2 * (Y : ℝ))) / (Y : ℝ)) := mul_div_assoc _ _ _
    _ ≤ C * (5 / Real.sqrt (Y : ℝ)) := mul_le_mul_of_nonneg_left hquot_le hC
    _ ≤ (C + 1) * (5 / Real.sqrt (Y : ℝ)) := by
        have hpos5 : 0 ≤ 5 / Real.sqrt (Y : ℝ) := by positivity
        nlinarith
    _ = (5 * (C + 1)) / Real.sqrt (Y : ℝ) := by ring
    _ < ε := h5_lt

private lemma summable_inv_nat_sq :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

private lemma summable_masked_moebius_div_sq (P : ℕ → Prop) :
    Summable (fun n : ℕ => if P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0) := by
  refine summable_inv_nat_sq.of_norm_bounded fun n => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
    exact div_le_div_of_nonneg_right (abs_moebius_real_le_one n) (sq_nonneg (n : ℝ))
  · rw [norm_zero]
    positivity

/-- Stripping a prime factor `p` from a masked Möbius inverse-square series multiplies the sum by
`(1 - 1 / p^2)^(-1)`. -/
private lemma tsum_moebius_div_sq_strip_prime {p : ℕ} (hp : p.Prime)
    {P : ℕ → Prop} (hP : ∀ m : ℕ, ¬ p ∣ m → (P (p * m) ↔ P m)) :
    (∑' n : ℕ, if P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0) =
      (1 - 1 / (p : ℝ) ^ 2) *
        ∑' n : ℕ, if ¬ p ∣ n ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0 := by
  let g₀ : ℕ → ℝ := fun n => if ¬ p ∣ n ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
  let g₁ : ℕ → ℝ := fun n => if p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0
  have hg₀ : Summable g₀ := summable_masked_moebius_div_sq _
  have hg₁ : Summable g₁ := summable_masked_moebius_div_sq _
  have hsplit : ∀ n : ℕ, (if P n then (μ n : ℝ) / (n : ℝ) ^ 2 else 0) = g₀ n + g₁ n := by
    intro n
    dsimp only [g₀, g₁]
    by_cases hpn : p ∣ n
    · by_cases hp2n : p ^ 2 ∣ n
      · have hnsq : ¬ Squarefree n := by
          intro hsq
          rcases hp2n with ⟨k, rfl⟩
          exact hp.not_unit (hsq p ⟨k, by ring⟩)
        simp [hpn, hp2n, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      · simp [hpn, hp2n]
    · simp [hpn]
  simp_rw [hsplit]
  rw [hg₀.tsum_add hg₁]
  have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
  have hout : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => p * m) → g₁ n = 0 := by
    intro n hn
    dsimp only [g₁]
    rw [if_neg]
    rintro ⟨⟨m, rfl⟩, _, _⟩
    exact hn ⟨m, rfl⟩
  rw [← Function.Injective.tsum_eq hinj hout]
  have hg₁_mul : ∀ m : ℕ, g₁ (p * m) = (-(1 / (p : ℝ) ^ 2)) * g₀ m := by
    intro m
    dsimp only [g₀, g₁]
    have hp_dvd : p ∣ p * m := dvd_mul_right p m
    have hp2_iff : p ^ 2 ∣ p * m ↔ p ∣ m := by
      rw [sq]
      exact Nat.mul_dvd_mul_iff_left hp.pos
    by_cases hpm : p ∣ m
    · have hp2m : p ^ 2 ∣ p * m := hp2_iff.mpr hpm
      simp [hpm, hp2m]
    · have hnp2 : ¬ p ^ 2 ∣ p * m := fun h => hpm (hp2_iff.mp h)
      have hPm := hP m hpm
      by_cases hmP : P m
      · have hpmP : P (p * m) := hPm.mpr hmP
        rw [if_pos ⟨hp_dvd, hnp2, hpmP⟩, if_pos ⟨hpm, hmP⟩]
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
        have hmu : μ (p * m) = - μ m := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp]
          ring
        rw [hmu]
        push_cast
        rw [mul_pow, neg_div, neg_div, div_mul_div_comm, one_mul]
      · have hnpmP : ¬ P (p * m) := fun h => hmP (hPm.mp h)
        simp [hmP, hnpmP]
  simp_rw [hg₁_mul, tsum_mul_left]
  change (∑' n : ℕ, g₀ n) + -(1 / (p : ℝ) ^ 2) * (∑' n : ℕ, g₀ n) =
    (1 - 1 / (p : ℝ) ^ 2) * (∑' n : ℕ, g₀ n)
  ring

private lemma tsum_moebius_div_sq_coprime_prime {p : ℕ} (hp : p.Prime) :
    (∑' d : ℕ, if Nat.Coprime d p then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
      (6 / Real.pi ^ 2) / (1 - 1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_ne : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 := by
    have hlt : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  have hstrip := tsum_moebius_div_sq_strip_prime hp (P := fun _ => True) (fun _ _ => Iff.rfl)
  simp only [if_true, and_true] at hstrip
  rw [_root_.RHTower.hasSum_moebius_div_sq.tsum_eq] at hstrip
  have hcongr :
      (∑' d : ℕ, if Nat.Coprime d p then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
        ∑' d : ℕ, if ¬ p ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0 := by
    refine tsum_congr fun d => ?_
    have hiff : Nat.Coprime d p ↔ ¬ p ∣ d := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd
    by_cases h : ¬ p ∣ d
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
  rw [hcongr]
  exact eq_div_of_mul_eq hp_ne (by rw [mul_comm]; exact hstrip.symm)

private lemma tsum_moebius_div_sq_coprime_two_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∑' d : ℕ, if Nat.Coprime d (p * q) then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
      (6 / Real.pi ^ 2) / ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hp_ne : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 := by
    have hlt : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  have hq_ne : 1 - 1 / (q : ℝ) ^ 2 ≠ 0 := by
    have hlt : 1 / (q : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  have hstrip_q := tsum_moebius_div_sq_strip_prime hq (P := fun _ => True) (fun _ _ => Iff.rfl)
  simp only [if_true, and_true] at hstrip_q
  rw [_root_.RHTower.hasSum_moebius_div_sq.tsum_eq] at hstrip_q
  have hp_pres_q : ∀ m : ℕ, ¬ p ∣ m → (¬ q ∣ p * m ↔ ¬ q ∣ m) := by
    intro m _
    constructor
    · exact fun h hqm => h (dvd_mul_of_dvd_right hqm p)
    · intro hqm hdiv
      rcases hq.dvd_mul.mp hdiv with hqp | hqm'
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
      · exact hqm hqm'
  have hstrip_p := tsum_moebius_div_sq_strip_prime hp (P := fun n => ¬ q ∣ n) hp_pres_q
  have hcongr :
      (∑' d : ℕ, if Nat.Coprime d (p * q) then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
        ∑' d : ℕ, if ¬ p ∣ d ∧ ¬ q ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0 := by
    refine tsum_congr fun d => ?_
    have hiff : Nat.Coprime d (p * q) ↔ ¬ p ∣ d ∧ ¬ q ∣ d := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_comm d p, Nat.coprime_comm d q,
        hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd]
    by_cases h : ¬ p ∣ d ∧ ¬ q ∣ d
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
  rw [hcongr]
  have hprod :
      ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2)) *
          (∑' d : ℕ, if ¬ p ∣ d ∧ ¬ q ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
        6 / Real.pi ^ 2 := by
    calc
      ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2)) *
          (∑' d : ℕ, if ¬ p ∣ d ∧ ¬ q ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0)
        = (1 - 1 / (q : ℝ) ^ 2) *
            ((1 - 1 / (p : ℝ) ^ 2) *
              ∑' d : ℕ, if ¬ p ∣ d ∧ ¬ q ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) := by ring
      _ = (1 - 1 / (q : ℝ) ^ 2) *
            (∑' d : ℕ, if ¬ q ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) := by rw [← hstrip_p]
      _ = 6 / Real.pi ^ 2 := hstrip_q.symm
  exact eq_div_of_mul_eq (mul_ne_zero hp_ne hq_ne) (by rw [mul_comm]; exact hprod)

/-- Uniform truncation bound for any masked Möbius inverse-square series weighted by a positive
real ratio `X ≤ K + 1`: `X * |∑_{1 ≤ d ≤ K} f(d) - ∑'_{d : ℕ} f(d)| ≤ 2`. -/
private lemma mul_abs_sum_masked_moebius_div_sq_sub_tsum_le
    (P : ℕ → Prop) {K : ℕ} {X : ℝ} (hX0 : 0 ≤ X) (hXK : X < (K : ℝ) + 1) :
    X *
        |(∑ d ∈ (Finset.Icc 1 K).filter P, (μ d : ℝ) / (d : ℝ) ^ 2) -
          (∑' d : ℕ, if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0)| ≤ 2 := by
  let f : ℕ → ℝ := fun d => if P d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  have hf : Summable f := summable_masked_moebius_div_sq P
  have hfin : (∑ d ∈ (Finset.Icc 1 K).filter P, (μ d : ℝ) / (d : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 K, f d := by
    rw [Finset.sum_filter]
  rw [hfin]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, zero_sub, abs_neg]
    have hX1 : X ≤ 1 := by simpa using hXK.le
    let w : ℕ → ℝ := fun n => if n = 0 then 0 else 1 / (n : ℝ) ^ 2
    have hw_nn : ∀ n, 0 ≤ w n := fun n => by dsimp only [w]; split_ifs <;> positivity
    have hw_le : ∀ n, w n ≤ 1 / (n : ℝ) ^ 2 := fun n => by
      dsimp only [w]; split_ifs <;> positivity
    have hw_sum : Summable w := Summable.of_nonneg_of_le hw_nn hw_le summable_inv_nat_sq
    have hw_bound : ∑' n, w n ≤ 2 := by
      refine hw_sum.tsum_le_of_sum_le fun s => ?_
      let M := s.sup id
      by_cases hM : 2 ≤ M
      · have hsub : s.erase 0 ⊆ insert 1 (Finset.Icc 2 M) := by
          intro n hn
          rcases Finset.mem_erase.mp hn with ⟨hn0, hns⟩
          have hle : n ≤ M := Finset.le_sup (f := id) hns
          by_cases hn1 : n = 1
          · subst hn1; exact Finset.mem_insert_self 1 _
          · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
        have hsum_s : ∑ n ∈ s, w n = ∑ n ∈ s.erase 0, 1 / (n : ℝ) ^ 2 := by
          by_cases h0 : 0 ∈ s
          · rw [← Finset.add_sum_erase s w h0]
            have hw0 : w 0 = 0 := if_pos rfl
            rw [hw0, zero_add]
            refine Finset.sum_congr rfl fun n hn => if_neg (Finset.mem_erase.mp hn).1
          · rw [Finset.erase_eq_of_notMem h0]
            refine Finset.sum_congr rfl fun n hn => if_neg (fun h => h0 (h ▸ hn))
        rw [hsum_s]
        have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
          (by positivity : (0 : ℝ) ≤ 1 / (i : ℝ) ^ 2)
        rw [Finset.sum_insert (by simp)] at hle1
        have htail := _root_.RHTower.sum_inv_sq_tail_le (D := 1) le_rfl M
        norm_num at hle1 htail
        linarith
      · have hsub : s.erase 0 ⊆ ({1} : Finset ℕ) := by
          intro n hn
          rcases Finset.mem_erase.mp hn with ⟨hn0, hns⟩
          have hle : n ≤ M := Finset.le_sup (f := id) hns
          exact Finset.mem_singleton.mpr (by omega)
        have hsum_s : ∑ n ∈ s, w n = ∑ n ∈ s.erase 0, 1 / (n : ℝ) ^ 2 := by
          by_cases h0 : 0 ∈ s
          · rw [← Finset.add_sum_erase s w h0]
            have hw0 : w 0 = 0 := if_pos rfl
            rw [hw0, zero_add]
            refine Finset.sum_congr rfl fun n hn => if_neg (Finset.mem_erase.mp hn).1
          · rw [Finset.erase_eq_of_notMem h0]
            refine Finset.sum_congr rfl fun n hn => if_neg (fun h => h0 (h ▸ hn))
        rw [hsum_s]
        have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
          (by positivity : (0 : ℝ) ≤ 1 / (i : ℝ) ^ 2)
        norm_num at hle1
        linarith
    have hnorm : Summable (fun n : ℕ => ‖f n‖) := hf.norm
    have htsum_le : |∑' d : ℕ, f d| ≤ 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hnorm).trans (le_trans ?_ hw_bound)
      refine Summable.tsum_le_tsum (fun n => ?_) hnorm hw_sum
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [f, w]
      · dsimp only [f, w]
        rw [if_neg hn.ne']
        split_ifs
        · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
          exact div_le_div_of_nonneg_right (abs_moebius_real_le_one n) (sq_nonneg (n : ℝ))
        · rw [norm_zero]; positivity
    nlinarith
  · have hK1 : 1 ≤ K := hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    let g : ℕ → ℝ := fun n => if n ≤ K then 0 else 1 / (n : ℝ) ^ 2
    have hgnn : ∀ n, 0 ≤ g n := fun n => by dsimp only [g]; split_ifs <;> positivity
    have hgle : ∀ n, g n ≤ 1 / (n : ℝ) ^ 2 := fun n => by dsimp only [g]; split_ifs <;> positivity
    have hgsum : Summable g := Summable.of_nonneg_of_le hgnn hgle summable_inv_nat_sq
    have hgbound : ∑' n, g n ≤ 1 / (K : ℝ) := by
      refine hgsum.tsum_le_of_sum_le fun s => ?_
      let M := s.sup id
      have hsub : s.filter (fun n => ¬ n ≤ K) ⊆ Finset.Icc (K + 1) M := by
        intro n hn
        rw [Finset.mem_filter] at hn
        exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_sup (f := id) hn.1⟩
      have hsplit : ∑ n ∈ s, g n = ∑ n ∈ s.filter (fun n => ¬ n ≤ K), 1 / (n : ℝ) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [g]; split_ifs <;> rfl
      rw [hsplit]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (_root_.RHTower.sum_inv_sq_tail_le hK1 M)
    have hcompl := hf.sum_add_tsum_compl (s := Finset.Icc 1 K)
    let T : Set ℕ := (↑(Finset.Icc 1 K) : Set ℕ)ᶜ
    have hdiff : (∑ d ∈ Finset.Icc 1 K, f d) - (∑' d : ℕ, f d) = -(∑' d : T, f (d : ℕ)) := by
      dsimp only [T]
      linarith [hcompl]
    rw [hdiff, abs_neg, ← Real.norm_eq_abs]
    have hnormsum : Summable (fun d : T => ‖f (d : ℕ)‖) := (hf.subtype T).norm
    have hbdd : ∀ d : T, ‖f (d : ℕ)‖ ≤ g (d : ℕ) := by
      rintro ⟨n, hn⟩
      dsimp only [T] at hn
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and, not_le] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [f, g]
      · have hnK : K < n := hn hn0
        dsimp only [f, g]
        rw [if_neg (by omega : ¬ n ≤ K)]
        split_ifs
        · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
          exact div_le_div_of_nonneg_right (abs_moebius_real_le_one n) (sq_nonneg (n : ℝ))
        · rw [norm_zero]; positivity
    have htail_le : ‖∑' d : T, f (d : ℕ)‖ ≤ 1 / (K : ℝ) :=
      (norm_tsum_le_tsum_norm hnormsum).trans <|
        (Summable.tsum_le_tsum hbdd hnormsum (hgsum.subtype T)).trans <|
          (Summable.tsum_subtype_le g T hgnn hgsum).trans hgbound
    have hX_le_2K : X ≤ 2 * (K : ℝ) := by linarith
    calc
      X * ‖∑' d : T, f (d : ℕ)‖
        ≤ (2 * (K : ℝ)) * (1 / (K : ℝ)) :=
          mul_le_mul hX_le_2K htail_le (norm_nonneg _) (by positivity)
      _ = 2 := by rw [mul_one_div, mul_div_cancel_right₀ _ hK_pos.ne']

/-! ## §4. Quantitative Masked & Unpunctured Row-Density Asymptotics -/

private lemma card_Icc_multiples (M m : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 M).filter (fun s => m ∣ s)).card = M / m := by
  have hbij :
      ((Finset.Icc 1 M).filter (fun s => m ∣ s)).card = (Finset.Icc 1 (M / m)).card := by
    refine Finset.card_bij (fun s _ => s / m) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      rcases hs with ⟨⟨hs1, hsM⟩, hms⟩
      have hmul : m * (s / m) = s := Nat.mul_div_cancel' hms
      have hq1 : 1 ≤ s / m := by
        by_contra h0
        have hzero : s / m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hzero, mul_zero] at hmul
        omega
      exact Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right hsM⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have hm₁ : m ∣ s₁ := (Finset.mem_filter.mp hs₁).2
      have hm₂ : m ∣ s₂ := (Finset.mem_filter.mp hs₂).2
      rw [← Nat.mul_div_cancel' hm₁, ← Nat.mul_div_cancel' hm₂, heq]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨m * k, ?_, Nat.mul_div_cancel_left k hm⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hm hk.1, ?_⟩, dvd_mul_right m k⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp hk.2
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private def sDensityFactor (h p q : ℕ) : ℝ :=
  (if p ∣ h then 1 - 1 / (p : ℝ) else 1) * (1 - 1 / (q : ℝ))

/-- Counting `1 ≤ s ≤ M` coprime to `q h` at `M = Y / m` agrees with `(Y / m) * sDensityFactor h p q`
within error `≤ 4` across all four inclusion-exclusion divisors `h ∈ {1, p, q, p q}`. -/
private lemma abs_card_coprime_Icc_sub_le {p q h Y m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hh : h ∈ ({1, p, q, p * q} : Finset ℕ)) (hm : 1 ≤ m) :
    |((((Finset.Icc 1 (Y / m)).filter (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) -
        ((Y : ℝ) / (m : ℝ)) * sDensityFactor h p q| ≤ 4 := by
  let M := Y / m
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hm_frac := _root_.RHTower.natDiv_frac_mem (N := Y) hm
  have hnp_q : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hnp_1 : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.one_pos h; omega
  by_cases hph : p ∣ h
  · have hh_cases : h = p ∨ h = p * q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact absurd hph hnp_1
      · exact Or.inl rfl
      · exact absurd hph hnp_q
      · exact Or.inr rfl
    have hcop_iff : ∀ s : ℕ, Nat.Coprime s (q * h) ↔ ¬ p ∣ s ∧ ¬ q ∣ s := by
      intro s
      rcases hh_cases with rfl | rfl
      · rw [Nat.coprime_mul_iff_right, Nat.coprime_comm s q, Nat.coprime_comm s p,
          hq.coprime_iff_not_dvd, hp.coprime_iff_not_dvd, and_comm]
      · rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
          Nat.coprime_comm s q, Nat.coprime_comm s p,
          hq.coprime_iff_not_dvd, hp.coprime_iff_not_dvd]
        tauto
    have hfilt_eq :
        (Finset.Icc 1 M).filter (fun s => Nat.Coprime s (q * h)) =
          (Finset.Icc 1 M) \
            (((Finset.Icc 1 M).filter (fun s => p ∣ s)) ∪
              ((Finset.Icc 1 M).filter (fun s => q ∣ s))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, hcop_iff]
      tauto
    let A := (Finset.Icc 1 M).filter (fun s => p ∣ s)
    let B := (Finset.Icc 1 M).filter (fun s => q ∣ s)
    have hAB_sub : A ∪ B ⊆ Finset.Icc 1 M :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hp_cop_q : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hnp_q
    have hAB_inter : A ∩ B = (Finset.Icc 1 M).filter (fun s => p * q ∣ s) := by
      ext s
      simp only [A, B, Finset.mem_inter, Finset.mem_filter]
      refine ⟨fun ⟨⟨hs, hps⟩, _, hqs⟩ => ⟨hs, hp_cop_q.mul_dvd_of_dvd_of_dvd hps hqs⟩,
        fun ⟨hs, hpqs⟩ => ⟨⟨hs, dvd_trans (dvd_mul_right p q) hpqs⟩,
          ⟨hs, dvd_trans (dvd_mul_left q p) hpqs⟩⟩⟩
    have hcard_union := Finset.card_union_add_card_inter A B
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hAB_sub
    have hcard_S : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hcard_A : A.card = M / p := card_Icc_multiples M p hp.pos
    have hcard_B : B.card = M / q := card_Icc_multiples M q hq.pos
    have hcard_AB : (A ∩ B).card = M / (p * q) := by
      rw [hAB_inter]
      exact card_Icc_multiples M (p * q) (Nat.mul_pos hp.pos hq.pos)
    have hcount_R :
        ((((Finset.Icc 1 M).filter (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) =
          (M : ℝ) - ((M / p : ℕ) : ℝ) - ((M / q : ℕ) : ℝ) + ((M / (p * q) : ℕ) : ℝ) := by
      rw [hfilt_eq]
      have hnat : ((Finset.Icc 1 M) \ (A ∪ B)).card + (M / p + M / q) = M + M / (p * q) := by
        omega
      have hcast : (((((Finset.Icc 1 M) \ (A ∪ B)).card + (M / p + M / q) : ℕ)) : ℝ) =
          (((M + M / (p * q) : ℕ)) : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) hnat
      push_cast at hcast
      linarith
    rw [hcount_R]
    unfold sDensityFactor
    rw [if_pos hph]
    have hfp := _root_.RHTower.natDiv_frac_mem (N := M) hp.pos
    have hfq := _root_.RHTower.natDiv_frac_mem (N := M) hq.pos
    have hfpq := _root_.RHTower.natDiv_frac_mem (N := M) (Nat.mul_pos hp.pos hq.pos)
    have hM_expand :
        (M : ℝ) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ))) =
          (M : ℝ) - (M : ℝ) / (p : ℝ) - (M : ℝ) / (q : ℝ) +
            (M : ℝ) / ((p * q : ℕ) : ℝ) := by
      push_cast
      ring
    have h01 : 0 ≤ (1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ)) ∧
        (1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ)) ≤ 1 := by
      have hp1 : 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
        have hpos : 0 < 1 / (p : ℝ) := by positivity
        have hle : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact ⟨by linarith, by linarith⟩
      have hq1 : 0 ≤ 1 - 1 / (q : ℝ) ∧ 1 - 1 / (q : ℝ) ≤ 1 := by
        have hpos : 0 < 1 / (q : ℝ) := by positivity
        have hle : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact ⟨by linarith, by linarith⟩
      exact ⟨mul_nonneg hp1.1 hq1.1, mul_le_one₀ hp1.2 hq1.1 hq1.2⟩
    have hdiff_split :
        ((M : ℝ) - ((M / p : ℕ) : ℝ) - ((M / q : ℕ) : ℝ) + ((M / (p * q) : ℕ) : ℝ)) -
            ((Y : ℝ) / (m : ℝ)) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ))) =
          ((M : ℝ) / (p : ℝ) - ((M / p : ℕ) : ℝ)) +
            ((M : ℝ) / (q : ℝ) - ((M / q : ℕ) : ℝ)) -
            ((M : ℝ) / ((p * q : ℕ) : ℝ) - ((M / (p * q) : ℕ) : ℝ)) -
            ((Y : ℝ) / (m : ℝ) - (M : ℝ)) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ))) := by
      linarith [hM_expand]
    rw [hdiff_split, abs_le]
    have hprod_ge : 0 ≤ ((Y : ℝ) / (m : ℝ) - (M : ℝ)) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ))) :=
      mul_nonneg hm_frac.1 h01.1
    have hprod_le : ((Y : ℝ) / (m : ℝ) - (M : ℝ)) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ))) ≤ 1 :=
      mul_le_one₀ hm_frac.2.le h01.1 h01.2
    constructor <;> linarith [hfp.1, hfp.2, hfq.1, hfq.2, hfpq.1, hfpq.2, hprod_ge, hprod_le]
  · have hh_cases : h = 1 ∨ h = q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (dvd_refl p) hph
      · exact Or.inr rfl
      · exact absurd (dvd_mul_right p q) hph
    have hcop_iff : ∀ s : ℕ, Nat.Coprime s (q * h) ↔ ¬ q ∣ s := by
      intro s
      rcases hh_cases with rfl | rfl
      · rw [mul_one, Nat.coprime_comm, hq.coprime_iff_not_dvd]
      · rw [Nat.coprime_mul_iff_right, and_self, Nat.coprime_comm, hq.coprime_iff_not_dvd]
    have hfilt_eq :
        (Finset.Icc 1 M).filter (fun s => Nat.Coprime s (q * h)) =
          (Finset.Icc 1 M).filter (fun s => ¬ q ∣ s) := by
      ext s
      simp only [Finset.mem_filter, hcop_iff]
    have hcard_part := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 M)
      (p := fun s => q ∣ s)
    have hcard_S : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hcard_B : ((Finset.Icc 1 M).filter (fun s => q ∣ s)).card = M / q :=
      card_Icc_multiples M q hq.pos
    have hcount_R :
        ((((Finset.Icc 1 M).filter (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) =
          (M : ℝ) - ((M / q : ℕ) : ℝ) := by
      rw [hfilt_eq]
      have hnat : M / q + ((Finset.Icc 1 M).filter (fun s => ¬ q ∣ s)).card = M := by omega
      have hcast : (((M / q + ((Finset.Icc 1 M).filter (fun s => ¬ q ∣ s)).card : ℕ)) : ℝ) =
          (M : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) hnat
      push_cast at hcast
      linarith
    rw [hcount_R]
    unfold sDensityFactor
    rw [if_neg hph, one_mul]
    have hfq := _root_.RHTower.natDiv_frac_mem (N := M) hq.pos
    have hq01 : 0 ≤ 1 - 1 / (q : ℝ) ∧ 1 - 1 / (q : ℝ) ≤ 1 := by
      have hpos : 0 < 1 / (q : ℝ) := by positivity
      have hle : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact ⟨by linarith, by linarith⟩
    have hdiff_split :
        ((M : ℝ) - ((M / q : ℕ) : ℝ)) - ((Y : ℝ) / (m : ℝ)) * (1 - 1 / (q : ℝ)) =
          ((M : ℝ) / (q : ℝ) - ((M / q : ℕ) : ℝ)) -
            ((Y : ℝ) / (m : ℝ) - (M : ℝ)) * (1 - 1 / (q : ℝ)) := by ring
    rw [hdiff_split, abs_le]
    have hprod_ge : 0 ≤ ((Y : ℝ) / (m : ℝ) - (M : ℝ)) * (1 - 1 / (q : ℝ)) :=
      mul_nonneg hm_frac.1 hq01.1
    have hprod_le : ((Y : ℝ) / (m : ℝ) - (M : ℝ)) * (1 - 1 / (q : ℝ)) ≤ 1 :=
      mul_le_one₀ hm_frac.2.le hq01.1 hq01.2
    constructor <;> linarith [hfq.1, hfq.2, hprod_ge, hprod_le]

private lemma totient_div_mul_sDensity_eq_rowDensity {p q h : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hh : h ∈ ({1, p, q, p * q} : Finset ℕ)) :
    ((Nat.totient (p * h) : ℝ) / ((p * h : ℕ) : ℝ)) *
        sDensityFactor h p q *
        ((6 / Real.pi ^ 2) / ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2))) =
      dilationRowDensityReal h p q := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hp_plus : (p : ℝ) + 1 ≠ 0 := by positivity
  have hq_plus : (q : ℝ) + 1 ≠ 0 := by positivity
  have hp_minus : (p : ℝ) - 1 ≠ 0 := by linarith
  have hq_minus : (q : ℝ) - 1 ≠ 0 := by linarith
  have hp_cop_q : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hnq_1 : ¬ q ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.one_pos h; omega
  have hnq_p : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have htot_ph :
      (Nat.totient (p * h) : ℝ) / ((p * h : ℕ) : ℝ) =
        (1 - 1 / (p : ℝ)) * (if q ∣ h then 1 - 1 / (q : ℝ) else 1) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · rw [mul_one, if_neg hnq_1, mul_one, Nat.totient_prime hp, Nat.cast_sub hp.pos]
      push_cast
      rw [sub_div, div_self hp0]
    · rw [if_neg hnq_p, mul_one, ← sq, Nat.totient_prime_pow hp (by omega : 0 < 2)]
      simp only [Nat.add_sub_cancel, pow_one, sq, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one]
      rw [mul_div_mul_left _ _ hp0, sub_div, div_self hp0]
    · rw [if_pos (dvd_refl q), Nat.totient_mul hp_cop_q, Nat.totient_prime hp, Nat.totient_prime hq,
        Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_sub hq.pos]
      push_cast
      rw [div_mul_div_comm, sub_div, div_self hp0, sub_div, div_self hq0]
    · rw [if_pos (dvd_mul_left q p), show p * (p * q) = p ^ 2 * q by ring,
        Nat.totient_mul (hp_cop_q.pow_left 2), Nat.totient_prime_pow hp (by omega : 0 < 2),
        Nat.totient_prime hq]
      simp only [Nat.add_sub_cancel, pow_one, sq, Nat.cast_mul, Nat.cast_sub hp.pos,
        Nat.cast_sub hq.pos, Nat.cast_one]
      rw [mul_assoc (p : ℝ), mul_assoc (p : ℝ), mul_div_mul_left _ _ hp0,
        ← div_mul_div_comm, sub_div, div_self hp0, sub_div, div_self hq0]
  rw [htot_ph]
  unfold sDensityFactor dilationRowDensityReal dilationRowDensityBaseReal
  have hp_ratio : (1 - 1 / (p : ℝ)) / (1 - 1 / (p : ℝ) ^ 2) = (p : ℝ) / ((p : ℝ) + 1) := by
    field_simp [hp0, hp_plus, hp_minus]
    ring
  have hq_ratio : (1 - 1 / (q : ℝ)) / (1 - 1 / (q : ℝ) ^ 2) = (q : ℝ) / ((q : ℝ) + 1) := by
    field_simp [hq0, hq_plus, hq_minus]
    ring
  calc
    (1 - 1 / (p : ℝ)) * (if q ∣ h then 1 - 1 / (q : ℝ) else 1) *
        ((if p ∣ h then 1 - 1 / (p : ℝ) else 1) * (1 - 1 / (q : ℝ))) *
        (6 / Real.pi ^ 2 / ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2)))
      = (6 / Real.pi ^ 2) * ((1 - 1 / (p : ℝ)) / (1 - 1 / (p : ℝ) ^ 2)) *
          ((1 - 1 / (q : ℝ)) / (1 - 1 / (q : ℝ) ^ 2)) *
          (if p ∣ h then 1 - 1 / (p : ℝ) else 1) *
          (if q ∣ h then 1 - 1 / (q : ℝ) else 1) := by
        simp only [div_mul_div_comm]
        ring
    _ = 6 / Real.pi ^ 2 * ((p : ℝ) / ((p : ℝ) + 1)) * ((q : ℝ) / ((q : ℝ) + 1)) *
          (if p ∣ h then 1 - 1 / (p : ℝ) else 1) *
          (if q ∣ h then 1 - 1 / (q : ℝ) else 1) := by
        rw [hp_ratio, hq_ratio]

/-- **Quantitative Masked Prime-Dilation Row-Density Asymptotic:** for `D ≥ 1`, distinct primes
`p ≠ q` with `p ∤ D` and `q ∤ D`, `h ∈ {1, p, q, p q}`, and `Y ≥ 1`,
`|∑_{1 ≤ y ≤ Y, gcd(y, q h) = 1} β_h(D, p; y) - Y σ_{-1}(D) A_h^ℝ(p, q)|
  ≤ 12 τ(D) (1 + log(2 Y))`. -/
theorem abs_sum_rowDensity_sub_mainTerm_le {D p q h Y : ℕ}
    (hD : 1 ≤ D) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpD : ¬ p ∣ D) (hqD : ¬ q ∣ D)
    (hh : h ∈ ({1, p, q, p * q} : Finset ℕ)) (hY : 1 ≤ Y) :
    |(∑ y ∈ (Finset.Icc 1 Y).filter (fun y => Nat.Coprime y (q * h)),
        dilationRowDensityTerm D p h y) -
      (Y : ℝ) * sigmaNegOne D * dilationRowDensityReal h p q| ≤
      12 * (D.divisors.card : ℝ) * (1 + Real.log (2 * (Y : ℝ))) := by
  have hh_pos : 0 < h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact Nat.one_pos
    · exact hp.pos
    · exact hq.pos
    · exact Nat.mul_pos hp.pos hq.pos
  have hlog2Y_nn : 0 ≤ Real.log (2 * (Y : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY; linarith)
  let Yset := (Finset.Icc 1 Y).filter (fun y => Nat.Coprime y (q * h))
  have hgcd_div : ∀ y : ℕ, (Nat.gcd D y).divisors = D.divisors.filter (fun g => g ∣ y) := by
    intro y
    ext g
    simp only [Nat.mem_divisors, Finset.mem_filter]
    have hD0 : D ≠ 0 := by omega
    have hgcd0 : Nat.gcd D y ≠ 0 := (Nat.gcd_pos_of_pos_left y hD).ne'
    exact ⟨fun ⟨hg, _⟩ => ⟨⟨hg.trans (Nat.gcd_dvd_left D y), hD0⟩,
        hg.trans (Nat.gcd_dvd_right D y)⟩,
      fun ⟨⟨hgD, _⟩, hgy⟩ => ⟨Nat.dvd_gcd hgD hgy, hgcd0⟩⟩
  have hswap_g :
      (∑ y ∈ Yset, dilationRowDensityTerm D p h y) =
        ∑ g ∈ D.divisors,
          ∑ t ∈ (Finset.Icc 1 (Y / g)).filter (fun t => Nat.Coprime t (q * h)),
            (Nat.totient (p * h * t) : ℝ) / ((p * h * t : ℕ) : ℝ) := by
    calc
      (∑ y ∈ Yset, dilationRowDensityTerm D p h y)
        = ∑ y ∈ Yset, ∑ g ∈ D.divisors,
            if g ∣ y then (Nat.totient (p * h * y / g) : ℝ) / ((p * h * y / g : ℕ) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          unfold dilationRowDensityTerm
          rw [hgcd_div y, Finset.sum_filter]
      _ = ∑ g ∈ D.divisors, ∑ y ∈ Yset.filter (fun y => g ∣ y),
            (Nat.totient (p * h * y / g) : ℝ) / ((p * h * y / g : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hg_dvd : g ∣ D := Nat.dvd_of_mem_divisors hg
          have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
          have hgp : Nat.Coprime g p :=
            (hp.coprime_iff_not_dvd.mpr fun hpg => hpD (hpg.trans hg_dvd)).symm
          have hgq : Nat.Coprime g q :=
            (hq.coprime_iff_not_dvd.mpr fun hqg => hqD (hqg.trans hg_dvd)).symm
          have hgh : Nat.Coprime g h := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hh
            rcases hh with rfl | rfl | rfl | rfl
            · exact Nat.coprime_one_right g
            · exact hgp
            · exact hgq
            · exact hgp.mul_right hgq
          have hg_qh : Nat.Coprime g (q * h) := hgq.mul_right hgh
          refine (Finset.sum_nbij' (fun t => g * t) (fun y => y / g) ?_ ?_ ?_ ?_ ?_).symm
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_Icc] at ht
            simp only [Yset, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨⟨Nat.mul_pos hg_pos ht.1.1, ?_⟩, hg_qh.mul_left ht.2⟩, dvd_mul_right g t⟩
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hg_pos).mp ht.1.2
          · intro y hy
            simp only [Yset, Finset.mem_filter, Finset.mem_Icc] at hy
            rcases hy with ⟨⟨⟨hy1, hyY⟩, hy_cop⟩, hgy⟩
            have hmul : g * (y / g) = y := Nat.mul_div_cancel' hgy
            have ht1 : 1 ≤ y / g := by
              by_contra h0
              have hz : y / g = 0 := Nat.eq_zero_of_not_pos h0
              rw [hz, mul_zero] at hmul
              omega
            rw [← hmul] at hy_cop
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨ht1, Nat.div_le_div_right hyY⟩,
                (Nat.coprime_mul_iff_left.mp hy_cop).2⟩
          · intro t _; exact Nat.mul_div_cancel_left t hg_pos
          · intro y hy; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
          · intro t _
            have hdiv : p * h * (g * t) / g = p * h * t := by
              rw [show p * h * (g * t) = (p * h * t) * g by ring]
              exact Nat.mul_div_cancel _ hg_pos
            rw [hdiv]
  rw [hswap_g]
  unfold sigmaNegOne
  have hmain_split :
      (Y : ℝ) * (∑ g ∈ D.divisors, 1 / (g : ℝ)) * dilationRowDensityReal h p q =
        ∑ g ∈ D.divisors, ((Y : ℝ) / (g : ℝ)) * dilationRowDensityReal h p q := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hmain_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_g : ∀ g ∈ D.divisors,
      |(∑ t ∈ (Finset.Icc 1 (Y / g)).filter (fun t => Nat.Coprime t (q * h)),
          (Nat.totient (p * h * t) : ℝ) / ((p * h * t : ℕ) : ℝ)) -
        ((Y : ℝ) / (g : ℝ)) * dilationRowDensityReal h p q| ≤
        12 * (1 + Real.log (2 * (Y : ℝ))) := by
    intro g hg
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
    let K := Y / g
    let α := (Nat.totient (p * h) : ℝ) / ((p * h : ℕ) : ℝ)
    have hα_01 : 0 ≤ α ∧ α ≤ 1 := by
      dsimp only [α]
      have hph_pos : 0 < p * h := Nat.mul_pos hp.pos hh_pos
      refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      exact_mod_cast Nat.totient_le (p * h)
    have hcop_pq_iff : ∀ d : ℕ,
        Nat.Coprime d (p * h) ∧ Nat.Coprime d (q * h) ↔ Nat.Coprime d (p * q) := by
      intro d
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        simp only [Nat.coprime_mul_iff_right, Nat.coprime_one_right_eq_true] <;> tauto
    have hswap_d :
        (∑ t ∈ (Finset.Icc 1 K).filter (fun t => Nat.Coprime t (q * h)),
            (Nat.totient (p * h * t) : ℝ) / ((p * h * t : ℕ) : ℝ)) =
          ∑ d ∈ (Finset.Icc 1 K).filter (fun d => Nat.Coprime d (p * q)),
            α * ((μ d : ℝ) / (d : ℝ)) *
              ((((Finset.Icc 1 (Y / (g * d))).filter
                (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) := by
      let Tset := (Finset.Icc 1 K).filter (fun t => Nat.Coprime t (q * h))
      calc
        (∑ t ∈ Tset, (Nat.totient (p * h * t) : ℝ) / ((p * h * t : ℕ) : ℝ))
          = ∑ t ∈ Tset,
              ∑ d ∈ Finset.Icc 1 K,
                if Nat.Coprime d (p * h) ∧ d ∣ t then α * ((μ d : ℝ) / (d : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
            rw [totient_div_mul_eq_moebius_coprime_sum (Nat.mul_pos hp.pos hh_pos) ht_Icc.1,
              Finset.mul_sum]
            have hdiv_eq : t.divisors.filter (fun d => d.Coprime (p * h)) =
                (Finset.Icc 1 K).filter (fun d => Nat.Coprime d (p * h) ∧ d ∣ t) := by
              ext d
              simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
              refine ⟨fun ⟨⟨hdt, ht0⟩, hdc⟩ =>
                  ⟨⟨Nat.pos_of_dvd_of_pos hdt ht_Icc.1,
                    (Nat.le_of_dvd ht_Icc.1 hdt).trans ht_Icc.2⟩, hdc, hdt⟩,
                fun ⟨_, hdc, hdt⟩ => ⟨⟨hdt, by omega⟩, hdc⟩⟩
            rw [hdiv_eq, Finset.sum_filter]
        _ = ∑ d ∈ Finset.Icc 1 K,
              ∑ t ∈ Tset,
                if Nat.Coprime d (p * h) ∧ d ∣ t then α * ((μ d : ℝ) / (d : ℝ)) else 0 :=
            Finset.sum_comm
        _ = ∑ d ∈ (Finset.Icc 1 K).filter (fun d => Nat.Coprime d (p * q)),
              α * ((μ d : ℝ) / (d : ℝ)) *
                ((((Finset.Icc 1 (Y / (g * d))).filter
                  (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
            by_cases hdpq : Nat.Coprime d (p * q)
            · rw [if_pos hdpq]
              obtain ⟨hd_ph, hd_qh⟩ := (hcop_pq_iff d).mpr hdpq
              have hinner :
                  (∑ t ∈ Tset, if Nat.Coprime d (p * h) ∧ d ∣ t then α * ((μ d : ℝ) / (d : ℝ)) else 0) =
                    (Tset.filter (fun t => d ∣ t)).card • (α * ((μ d : ℝ) / (d : ℝ))) := by
                rw [← Finset.sum_filter]
                have hfeq : Tset.filter (fun t => Nat.Coprime d (p * h) ∧ d ∣ t) =
                    Tset.filter (fun t => d ∣ t) := by
                  ext t; simp [hd_ph]
                rw [hfeq, Finset.sum_const]
              rw [hinner, nsmul_eq_mul, mul_comm]
              congr 1
              apply congrArg (fun k : ℕ => (k : ℝ))
              have hdiv_gd : K / d = Y / (g * d) := Nat.div_div_eq_div_mul Y g d
              rw [← hdiv_gd]
              refine Finset.card_bij (fun t _ => t / d) ?_ ?_ ?_
              · intro t ht
                simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht
                rcases ht with ⟨⟨⟨ht1, htK⟩, ht_cop⟩, hdt⟩
                have hmul : d * (t / d) = t := Nat.mul_div_cancel' hdt
                have hs1 : 1 ≤ t / d := by
                  by_contra h0
                  have hz : t / d = 0 := Nat.eq_zero_of_not_pos h0
                  rw [hz, mul_zero] at hmul; omega
                rw [← hmul] at ht_cop
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_Icc.mpr ⟨hs1, Nat.div_le_div_right htK⟩,
                    (Nat.coprime_mul_iff_left.mp ht_cop).2⟩
              · intro t₁ ht₁ t₂ ht₂ heq
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ht₁).2,
                  ← Nat.mul_div_cancel' (Finset.mem_filter.mp ht₂).2, heq]
              · intro s hs
                simp only [Finset.mem_filter, Finset.mem_Icc] at hs
                refine ⟨d * s, ?_, Nat.mul_div_cancel_left s hd_pos⟩
                simp only [Tset, Finset.mem_filter, Finset.mem_Icc]
                refine ⟨⟨⟨Nat.mul_pos hd_pos hs.1.1, ?_⟩, hd_qh.mul_left hs.2⟩, dvd_mul_right d s⟩
                rw [mul_comm]
                exact (Nat.le_div_iff_mul_le hd_pos).mp hs.1.2
            · rw [if_neg hdpq]
              refine Finset.sum_eq_zero fun t ht => ?_
              rw [if_neg]
              rintro ⟨hd_ph, hdt⟩
              have ht_cop : Nat.Coprime t (q * h) := (Finset.mem_filter.mp ht).2
              have hd_qh : Nat.Coprime d (q * h) := ht_cop.coprime_dvd_left hdt
              exact hdpq ((hcop_pq_iff d).mp ⟨hd_ph, hd_qh⟩)
    rw [hswap_d]
    let Dset := (Finset.Icc 1 K).filter (fun d => Nat.Coprime d (p * q))
    let approxSum :=
      ∑ d ∈ Dset, α * ((μ d : ℝ) / (d : ℝ)) * (((Y : ℝ) / ((g : ℝ) * (d : ℝ))) * sDensityFactor h p q)
    have hround :
        |(∑ d ∈ Dset,
            α * ((μ d : ℝ) / (d : ℝ)) *
              ((((Finset.Icc 1 (Y / (g * d))).filter
                (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ)) - approxSum| ≤
          4 * (1 + Real.log (2 * (Y : ℝ))) := by
      dsimp only [approxSum]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ d ∈ Dset,
          |α * ((μ d : ℝ) / (d : ℝ)) *
              ((((Finset.Icc 1 (Y / (g * d))).filter
                (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) -
            α * ((μ d : ℝ) / (d : ℝ)) * (((Y : ℝ) / ((g : ℝ) * (d : ℝ))) * sDensityFactor h p q)| ≤
            4 * (1 / (d : ℝ)) := by
        intro d hd
        have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hd_pos : 0 < d := hd_Icc.1
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hα_01.1, abs_div, abs_of_pos hdR_pos]
        have h1 : α * (|(μ d : ℝ)| / (d : ℝ)) ≤ 1 / (d : ℝ) := by
          calc
            α * (|(μ d : ℝ)| / (d : ℝ))
              ≤ 1 * (1 / (d : ℝ)) :=
                mul_le_mul hα_01.2
                  (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) hdR_pos.le)
                  (by positivity) zero_le_one
            _ = 1 / (d : ℝ) := one_mul _
        have h2 :
            |((((Finset.Icc 1 (Y / (g * d))).filter
                (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) -
              ((Y : ℝ) / ((g * d : ℕ) : ℝ)) * sDensityFactor h p q| ≤ 4 :=
          abs_card_coprime_Icc_sub_le hp hq hpq hh (Nat.mul_pos hg_pos hd_pos)
        rw [Nat.cast_mul] at h2
        calc
          α * (|(μ d : ℝ)| / (d : ℝ)) *
              |((((Finset.Icc 1 (Y / (g * d))).filter
                  (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) -
                ((Y : ℝ) / ((g : ℝ) * (d : ℝ))) * sDensityFactor h p q|
            ≤ (1 / (d : ℝ)) * 4 :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = 4 * (1 / (d : ℝ)) := mul_comm _ _
      have hsub_DY : Dset ⊆ Finset.Icc 1 Y := by
        intro d hd
        have hdK := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_Icc.mpr ⟨hdK.1, hdK.2.trans (Nat.div_le_self Y g)⟩
      calc
        ∑ d ∈ Dset,
            |α * ((μ d : ℝ) / (d : ℝ)) *
                ((((Finset.Icc 1 (Y / (g * d))).filter
                  (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ) -
              α * ((μ d : ℝ) / (d : ℝ)) * (((Y : ℝ) / ((g : ℝ) * (d : ℝ))) * sDensityFactor h p q)|
          ≤ ∑ d ∈ Dset, 4 * (1 / (d : ℝ)) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ d ∈ Finset.Icc 1 Y, 4 * (1 / (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_DY fun _ _ _ => by positivity
        _ = 4 * ∑ d ∈ Finset.Icc 1 Y, 1 / (d : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (1 + Real.log (2 * (Y : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log_two_mul hY) (by positivity)
    have happrox_rewrite :
        approxSum =
          (α * sDensityFactor h p q) * ((Y : ℝ) / (g : ℝ)) *
            ∑ d ∈ Dset, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      dsimp only [approxSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [sq, div_mul_div_comm]
      ring
    have hmain_rewrite :
        ((Y : ℝ) / (g : ℝ)) * dilationRowDensityReal h p q =
          (α * sDensityFactor h p q) * ((Y : ℝ) / (g : ℝ)) *
            (∑' d : ℕ, if Nat.Coprime d (p * q) then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) := by
      rw [tsum_moebius_div_sq_coprime_two_primes hp hq hpq,
        ← totient_div_mul_sDensity_eq_rowDensity hp hq hpq hh]
      dsimp only [α]
      ring
    have hs_01 : 0 ≤ sDensityFactor h p q ∧ sDensityFactor h p q ≤ 1 := by
      unfold sDensityFactor
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have hq1 : 0 ≤ 1 - 1 / (q : ℝ) ∧ 1 - 1 / (q : ℝ) ≤ 1 :=
        ⟨by have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith,
         by have : 0 < 1 / (q : ℝ) := by positivity; linarith⟩
      split_ifs
      · have hp1 : 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 :=
          ⟨by have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith,
           by have : 0 < 1 / (p : ℝ) := by positivity; linarith⟩
        exact ⟨mul_nonneg hp1.1 hq1.1, mul_le_one₀ hp1.2 hq1.1 hq1.2⟩
      · simpa using hq1
    have hαs_01 : 0 ≤ α * sDensityFactor h p q ∧ α * sDensityFactor h p q ≤ 1 :=
      ⟨mul_nonneg hα_01.1 hs_01.1, mul_le_one₀ hα_01.2 hs_01.1 hs_01.2⟩
    have hXK : (Y : ℝ) / (g : ℝ) < (K : ℝ) + 1 := by
      have hfrac := (_root_.RHTower.natDiv_frac_mem (N := Y) hg_pos).2
      dsimp only [K]
      linarith
    have htail :
        |approxSum - ((Y : ℝ) / (g : ℝ)) * dilationRowDensityReal h p q| ≤ 2 := by
      rw [happrox_rewrite, hmain_rewrite]
      have hfac :
          (α * sDensityFactor h p q) * ((Y : ℝ) / (g : ℝ)) * (∑ d ∈ Dset, (μ d : ℝ) / (d : ℝ) ^ 2) -
            (α * sDensityFactor h p q) * ((Y : ℝ) / (g : ℝ)) *
              (∑' d : ℕ, if Nat.Coprime d (p * q) then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
          (α * sDensityFactor h p q) *
            (((Y : ℝ) / (g : ℝ)) *
              ((∑ d ∈ Dset, (μ d : ℝ) / (d : ℝ) ^ 2) -
                (∑' d : ℕ, if Nat.Coprime d (p * q) then (μ d : ℝ) / (d : ℝ) ^ 2 else 0))) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hαs_01.1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Y : ℝ) / (g : ℝ))]
      have h2 := mul_abs_sum_masked_moebius_div_sq_sub_tsum_le
        (fun d => Nat.Coprime d (p * q)) (by positivity) hXK
      nlinarith [hαs_01.2]
    have htri := abs_sub_le
      (∑ d ∈ Dset,
        α * ((μ d : ℝ) / (d : ℝ)) *
          ((((Finset.Icc 1 (Y / (g * d))).filter
            (fun s => Nat.Coprime s (q * h))).card : ℕ) : ℝ))
      approxSum
      (((Y : ℝ) / (g : ℝ)) * dilationRowDensityReal h p q)
    linarith [htri, hround, htail, hlog2Y_nn]
  calc
    ∑ g ∈ D.divisors,
        |(∑ t ∈ (Finset.Icc 1 (Y / g)).filter (fun t => Nat.Coprime t (q * h)),
            (Nat.totient (p * h * t) : ℝ) / ((p * h * t : ℕ) : ℝ)) -
          ((Y : ℝ) / (g : ℝ)) * dilationRowDensityReal h p q|
      ≤ ∑ _g ∈ D.divisors, 12 * (1 + Real.log (2 * (Y : ℝ))) := Finset.sum_le_sum hper_g
    _ = 12 * (D.divisors.card : ℝ) * (1 + Real.log (2 * (Y : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Unit-Fibre Row-Density Mean Limit:** specializing `D = 1` shows that the unit-fibre masked
totient average converges to `A_h^ℝ(p, q)` (strictly smaller than `σ_{-1}(D) A_h^ℝ(p, q)` for every
`D ≥ 2`). -/
theorem tendsto_unitFibreRowDensity_mean {p q h : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hh : h ∈ ({1, p, q, p * q} : Finset ℕ)) :
    Filter.Tendsto
      (fun Y : ℕ =>
        (1 / (Y : ℝ)) *
          ∑ y ∈ (Finset.Icc 1 Y).filter (fun y => Nat.Coprime y (q * h)),
            (Nat.totient (p * h * y) : ℝ) / ((p * h * y : ℕ) : ℝ))
      Filter.atTop
      (nhds (dilationRowDensityReal h p q)) := by
  have hnp1 : ¬ p ∣ 1 := fun hd => by have := Nat.le_of_dvd Nat.one_pos hd; omega
  have hnq1 : ¬ q ∣ 1 := fun hd => by have := Nat.le_of_dvd Nat.one_pos hd; omega
  refine tendsto_div_of_abs_sub_le_mul_log (C := 12) (by positivity) fun Y hY => ?_
  have hmain := abs_sum_rowDensity_sub_mainTerm_le (D := 1) le_rfl hp hq hpq hnp1 hnq1 hh hY
  have hterm : ∀ y : ℕ,
      dilationRowDensityTerm 1 p h y =
        (Nat.totient (p * h * y) : ℝ) / ((p * h * y : ℕ) : ℝ) := by
    intro y
    unfold dilationRowDensityTerm
    simp [Nat.gcd_one_left]
  have hsig1 : sigmaNegOne 1 = 1 := by
    unfold sigmaNegOne
    simp
  have hcard1 : ((1 : ℕ).divisors.card : ℝ) = 1 := by simp
  simp_rw [hterm] at hmain
  rw [hsig1, hcard1, mul_one, mul_one] at hmain
  exact hmain

/-- Quantitative unpunctured row-density bound at `h = 1`: omitting `gcd(y, q) = 1` inflates the
asymptotic slope by `(q + 1) / q`. -/
theorem abs_sum_unpuncturedRowDensity_one_sub_le {D p q Y : ℕ}
    (hD : 1 ≤ D) (hp : p.Prime) (hq : q.Prime) (hY : 1 ≤ Y) :
    |(∑ y ∈ Finset.Icc 1 Y, dilationRowDensityTerm D p 1 y) -
      (Y : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * sigmaNegOne D * dilationRowDensityBaseReal p q| ≤
      6 * (D.divisors.card : ℝ) * (1 + Real.log (2 * (Y : ℝ))) := by
  have hlog2Y_nn : 0 ≤ Real.log (2 * (Y : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY; linarith)
  have hgcd_div : ∀ y : ℕ, (Nat.gcd D y).divisors = D.divisors.filter (fun g => g ∣ y) := by
    intro y
    ext g
    simp only [Nat.mem_divisors, Finset.mem_filter]
    have hD0 : D ≠ 0 := by omega
    have hgcd0 : Nat.gcd D y ≠ 0 := (Nat.gcd_pos_of_pos_left y hD).ne'
    exact ⟨fun ⟨hg, _⟩ => ⟨⟨hg.trans (Nat.gcd_dvd_left D y), hD0⟩,
        hg.trans (Nat.gcd_dvd_right D y)⟩,
      fun ⟨⟨hgD, _⟩, hgy⟩ => ⟨Nat.dvd_gcd hgD hgy, hgcd0⟩⟩
  have hswap_g :
      (∑ y ∈ Finset.Icc 1 Y, dilationRowDensityTerm D p 1 y) =
        ∑ g ∈ D.divisors,
          ∑ t ∈ Finset.Icc 1 (Y / g),
            (Nat.totient (p * t) : ℝ) / ((p * t : ℕ) : ℝ) := by
    calc
      (∑ y ∈ Finset.Icc 1 Y, dilationRowDensityTerm D p 1 y)
        = ∑ y ∈ Finset.Icc 1 Y, ∑ g ∈ D.divisors,
            if g ∣ y then (Nat.totient (p * y / g) : ℝ) / ((p * y / g : ℕ) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          unfold dilationRowDensityTerm
          rw [mul_one, hgcd_div y, Finset.sum_filter]
      _ = ∑ g ∈ D.divisors, ∑ y ∈ (Finset.Icc 1 Y).filter (fun y => g ∣ y),
            (Nat.totient (p * y / g) : ℝ) / ((p * y / g : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
          refine (Finset.sum_nbij' (fun t => g * t) (fun y => y / g) ?_ ?_ ?_ ?_ ?_).symm
          · intro t ht
            rw [Finset.mem_Icc] at ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos ht.1, ?_⟩,
              dvd_mul_right g t⟩
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hg_pos).mp ht.2
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_Icc] at hy
            rcases hy with ⟨⟨hy1, hyY⟩, hgy⟩
            have hmul : g * (y / g) = y := Nat.mul_div_cancel' hgy
            have ht1 : 1 ≤ y / g := by
              by_contra h0
              have hz : y / g = 0 := Nat.eq_zero_of_not_pos h0
              rw [hz, mul_zero] at hmul; omega
            exact Finset.mem_Icc.mpr ⟨ht1, Nat.div_le_div_right hyY⟩
          · intro t _; exact Nat.mul_div_cancel_left t hg_pos
          · intro y hy; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
          · intro t _
            have hdiv : p * (g * t) / g = p * t := by
              rw [show p * (g * t) = (p * t) * g by ring]
              exact Nat.mul_div_cancel _ hg_pos
            rw [hdiv]
  rw [hswap_g]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hq_plus : (q : ℝ) + 1 ≠ 0 := by positivity
  have hslope_eq :
      (((q : ℝ) + 1) / (q : ℝ)) * dilationRowDensityBaseReal p q =
        (6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)) := by
    unfold dilationRowDensityBaseReal
    calc
      (((q : ℝ) + 1) / (q : ℝ)) * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)) * ((q : ℝ) / ((q : ℝ) + 1)))
        = (6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)) *
            ((((q : ℝ) + 1) * (q : ℝ)) / ((q : ℝ) * ((q : ℝ) + 1))) := by
          simp only [div_mul_div_comm]
          ring
      _ = (6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)) := by
          rw [mul_comm ((q : ℝ) + 1) (q : ℝ), div_self (mul_ne_zero hq0 hq_plus), mul_one]
  have hmain_split :
      (Y : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * sigmaNegOne D * dilationRowDensityBaseReal p q =
        ∑ g ∈ D.divisors,
          ((Y : ℝ) / (g : ℝ)) * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))) := by
    rw [show (Y : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * sigmaNegOne D * dilationRowDensityBaseReal p q =
        (Y : ℝ) * sigmaNegOne D * ((((q : ℝ) + 1) / (q : ℝ)) * dilationRowDensityBaseReal p q) by ring,
      hslope_eq]
    unfold sigmaNegOne
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hmain_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp_plus : (p : ℝ) + 1 ≠ 0 := by positivity
  have hp_minus : (p : ℝ) - 1 ≠ 0 := by linarith
  have hα_val : (Nat.totient p : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_one, sub_div, div_self hp0]
  have hα_tsum :
      (1 - 1 / (p : ℝ)) * (∑' d : ℕ, if Nat.Coprime d p then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
        (6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)) := by
    rw [tsum_moebius_div_sq_coprime_prime hp]
    have hp_ratio : (1 - 1 / (p : ℝ)) / (1 - 1 / (p : ℝ) ^ 2) = (p : ℝ) / ((p : ℝ) + 1) := by
      field_simp [hp0, hp_plus, hp_minus]; ring
    rw [← hp_ratio]
    ring
  have hper_g : ∀ g ∈ D.divisors,
      |(∑ t ∈ Finset.Icc 1 (Y / g), (Nat.totient (p * t) : ℝ) / ((p * t : ℕ) : ℝ)) -
        ((Y : ℝ) / (g : ℝ)) * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)))| ≤
        6 * (1 + Real.log (2 * (Y : ℝ))) := by
    intro g hg
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
    let K := Y / g
    let Dset := (Finset.Icc 1 K).filter (fun d => Nat.Coprime d p)
    have hswap_d :
        (∑ t ∈ Finset.Icc 1 K, (Nat.totient (p * t) : ℝ) / ((p * t : ℕ) : ℝ)) =
          ∑ d ∈ Dset, (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) * ((Y / (g * d) : ℕ) : ℝ) := by
      calc
        (∑ t ∈ Finset.Icc 1 K, (Nat.totient (p * t) : ℝ) / ((p * t : ℕ) : ℝ))
          = ∑ t ∈ Finset.Icc 1 K,
              ∑ d ∈ Finset.Icc 1 K,
                if Nat.Coprime d p ∧ d ∣ t then (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have ht_Icc := Finset.mem_Icc.mp ht
            rw [totient_div_mul_eq_moebius_coprime_sum hp.pos ht_Icc.1, hα_val, Finset.mul_sum]
            have hdiv_eq : t.divisors.filter (fun d => d.Coprime p) =
                (Finset.Icc 1 K).filter (fun d => Nat.Coprime d p ∧ d ∣ t) := by
              ext d
              simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
              exact ⟨fun ⟨⟨hdt, _⟩, hdc⟩ =>
                  ⟨⟨Nat.pos_of_dvd_of_pos hdt ht_Icc.1,
                    (Nat.le_of_dvd ht_Icc.1 hdt).trans ht_Icc.2⟩, hdc, hdt⟩,
                fun ⟨_, hdc, hdt⟩ => ⟨⟨hdt, by omega⟩, hdc⟩⟩
            rw [hdiv_eq, Finset.sum_filter]
        _ = ∑ d ∈ Finset.Icc 1 K,
              ∑ t ∈ Finset.Icc 1 K,
                if Nat.Coprime d p ∧ d ∣ t then (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) else 0 :=
            Finset.sum_comm
        _ = _ := by
            dsimp only [Dset]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
            by_cases hdp : Nat.Coprime d p
            · rw [if_pos hdp]
              have hinner :
                  (∑ t ∈ Finset.Icc 1 K,
                      if Nat.Coprime d p ∧ d ∣ t then (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) else 0) =
                    ((Finset.Icc 1 K).filter (fun t => d ∣ t)).card •
                      ((1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ))) := by
                rw [← Finset.sum_filter]
                have hfeq : (Finset.Icc 1 K).filter (fun t => Nat.Coprime d p ∧ d ∣ t) =
                    (Finset.Icc 1 K).filter (fun t => d ∣ t) := by
                  ext t; simp [hdp]
                rw [hfeq, Finset.sum_const]
              rw [hinner, card_Icc_multiples K d hd_pos, Nat.div_div_eq_div_mul Y g d,
                nsmul_eq_mul, mul_comm]
            · simp [if_neg hdp, hdp]
    rw [hswap_d]
    let approxSum :=
      ∑ d ∈ Dset, (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) * ((Y : ℝ) / ((g : ℝ) * (d : ℝ)))
    have hp01 : 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 :=
      ⟨by have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith,
       by have : 0 < 1 / (p : ℝ) := by positivity; linarith⟩
    have hround :
        |(∑ d ∈ Dset, (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) * ((Y / (g * d) : ℕ) : ℝ)) -
            approxSum| ≤ 1 + Real.log (2 * (Y : ℝ)) := by
      dsimp only [approxSum]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ d ∈ Dset,
          |(1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) * ((Y / (g * d) : ℕ) : ℝ) -
            (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) * ((Y : ℝ) / ((g : ℝ) * (d : ℝ)))| ≤
            1 / (d : ℝ) := by
        intro d hd
        have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp01.1, abs_div, abs_of_pos hdR_pos]
        have hfrac := _root_.RHTower.natDiv_frac_mem (N := Y) (Nat.mul_pos hg_pos hd_pos)
        rw [Nat.cast_mul] at hfrac
        have habs_frac : |((Y / (g * d) : ℕ) : ℝ) - (Y : ℝ) / ((g : ℝ) * (d : ℝ))| ≤ 1 := by
          rw [abs_sub_comm, abs_of_nonneg hfrac.1]
          exact hfrac.2.le
        have h1 : (1 - 1 / (p : ℝ)) * (|(μ d : ℝ)| / (d : ℝ)) ≤ 1 / (d : ℝ) := by
          calc
            (1 - 1 / (p : ℝ)) * (|(μ d : ℝ)| / (d : ℝ))
              ≤ 1 * (1 / (d : ℝ)) :=
                mul_le_mul hp01.2
                  (div_le_div_of_nonneg_right (abs_moebius_real_le_one d) hdR_pos.le)
                  (by positivity) zero_le_one
            _ = 1 / (d : ℝ) := one_mul _
        calc
          (1 - 1 / (p : ℝ)) * (|(μ d : ℝ)| / (d : ℝ)) *
              |((Y / (g * d) : ℕ) : ℝ) - (Y : ℝ) / ((g : ℝ) * (d : ℝ))|
            ≤ (1 / (d : ℝ)) * 1 := mul_le_mul h1 habs_frac (abs_nonneg _) (by positivity)
          _ = 1 / (d : ℝ) := mul_one _
      have hsub_DY : Dset ⊆ Finset.Icc 1 Y := by
        intro d hd
        have hdK := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_Icc.mpr ⟨hdK.1, hdK.2.trans (Nat.div_le_self Y g)⟩
      exact (Finset.sum_le_sum hterm_le).trans <|
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_DY fun _ _ _ => by positivity).trans
          (sum_inv_Icc_le_one_add_log_two_mul hY)
    have happrox_rewrite :
        approxSum = (1 - 1 / (p : ℝ)) * ((Y : ℝ) / (g : ℝ)) * ∑ d ∈ Dset, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      dsimp only [approxSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [sq, div_mul_div_comm]
      ring
    have hXK : (Y : ℝ) / (g : ℝ) < (K : ℝ) + 1 := by
      have hfrac := (_root_.RHTower.natDiv_frac_mem (N := Y) hg_pos).2
      dsimp only [K]; linarith
    have htail :
        |approxSum - ((Y : ℝ) / (g : ℝ)) * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)))| ≤ 2 := by
      rw [happrox_rewrite, ← hα_tsum]
      have hfac :
          (1 - 1 / (p : ℝ)) * ((Y : ℝ) / (g : ℝ)) * (∑ d ∈ Dset, (μ d : ℝ) / (d : ℝ) ^ 2) -
            ((Y : ℝ) / (g : ℝ)) *
              ((1 - 1 / (p : ℝ)) * ∑' d : ℕ, if Nat.Coprime d p then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) =
          (1 - 1 / (p : ℝ)) *
            (((Y : ℝ) / (g : ℝ)) *
              ((∑ d ∈ Dset, (μ d : ℝ) / (d : ℝ) ^ 2) -
                (∑' d : ℕ, if Nat.Coprime d p then (μ d : ℝ) / (d : ℝ) ^ 2 else 0))) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hp01.1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Y : ℝ) / (g : ℝ))]
      have h2 := mul_abs_sum_masked_moebius_div_sq_sub_tsum_le
        (fun d => Nat.Coprime d p) (by positivity) hXK
      nlinarith [hp01.2]
    have htri := abs_sub_le
      (∑ d ∈ Dset, (1 - 1 / (p : ℝ)) * ((μ d : ℝ) / (d : ℝ)) * ((Y / (g * d) : ℕ) : ℝ))
      approxSum
      (((Y : ℝ) / (g : ℝ)) * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1))))
    linarith [htri, hround, htail, hlog2Y_nn]
  calc
    ∑ g ∈ D.divisors,
        |(∑ t ∈ Finset.Icc 1 (Y / g), (Nat.totient (p * t) : ℝ) / ((p * t : ℕ) : ℝ)) -
          ((Y : ℝ) / (g : ℝ)) * ((6 / Real.pi ^ 2) * ((p : ℝ) / ((p : ℝ) + 1)))|
      ≤ ∑ _g ∈ D.divisors, 6 * (1 + Real.log (2 * (Y : ℝ))) := Finset.sum_le_sum hper_g
    _ = 6 * (D.divisors.card : ℝ) * (1 + Real.log (2 * (Y : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Unpunctured Row-Density Mean Limit at `h = 1`:** omitting the dilation coprimality filter
`gcd(y, q) = 1` inflates the row mean from `σ_{-1}(D) A_1^ℝ(p, q)` to
`((q + 1) / q) σ_{-1}(D) A_1^ℝ(p, q)`. -/
theorem tendsto_unpuncturedRowDensity_one_mean {D p q : ℕ}
    (hD : 1 ≤ D) (hp : p.Prime) (hq : q.Prime) :
    Filter.Tendsto
      (fun Y : ℕ => (1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y, dilationRowDensityTerm D p 1 y)
      Filter.atTop
      (nhds ((((q : ℝ) + 1) / (q : ℝ)) * sigmaNegOne D * dilationRowDensityBaseReal p q)) := by
  refine tendsto_div_of_abs_sub_le_mul_log (C := 6 * (D.divisors.card : ℝ)) (by positivity)
    fun Y hY => ?_
  have h := abs_sum_unpuncturedRowDensity_one_sub_le hD hp hq hY
  have heq : (Y : ℝ) * ((((q : ℝ) + 1) / (q : ℝ)) * sigmaNegOne D * dilationRowDensityBaseReal p q) =
      (Y : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * sigmaNegOne D * dilationRowDensityBaseReal p q := by ring
  rw [heq]
  exact h

/-! ## §5. Uniform Subpower Negative Divisor-Moment Bound `σ_{-3/4}(D)` -/

private def rpowArith (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n : ℝ) ^ s, if_pos rfl⟩

private lemma rpowArith_isMultiplicative (s : ℝ) : (rpowArith s).IsMultiplicative := by
  refine ⟨?_, fun {m n} _ => ?_⟩
  · simp [rpowArith]
  · simp only [rpowArith, ArithmeticFunction.coe_mk]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm hn
    rw [if_neg hmn, if_neg hm, if_neg hn, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

private lemma sigmaNegThreeQuarters_mul_of_coprime {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    sigmaNegThreeQuarters (a * b) = sigmaNegThreeQuarters a * sigmaNegThreeQuarters b := by
  let F : ArithmeticFunction ℝ :=
    rpowArith (-(3 / 4 : ℝ)) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hF_mult : F.IsMultiplicative :=
    (rpowArith_isMultiplicative _).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hF_eq : ∀ {n : ℕ}, 0 < n → F n = sigmaNegThreeQuarters n := by
    intro n _
    dsimp only [F]
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    unfold sigmaNegThreeQuarters rpowArith
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [(Nat.pos_of_mem_divisors hm).ne']
  rw [← hF_eq (Nat.mul_pos ha hb), ← hF_eq ha, ← hF_eq hb]
  exact hF_mult.map_mul_of_coprime hab

private lemma one_sub_mul_geom_sum (r : ℝ) (m : ℕ) :
    (1 - r) * (∑ j ∈ Finset.range m, r ^ j) = 1 - r ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma prime_rpow_neg_three_quarters_le_two_thirds {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h32_le : (3 / 2 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
    have hpow4 : ((3 / 2 : ℝ)) ^ (4 : ℕ) ≤ ((p : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      have hr : ((p : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (p : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hp_pos.le]
        norm_num
        exact Real.rpow_natCast (p : ℝ) 3
      rw [hr]
      have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ (3 : ℕ) := by
        calc
          (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (p : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hp2 3
      linarith [show ((3 / 2 : ℝ)) ^ (4 : ℕ) = 81 / 16 by norm_num, hp3]
    by_contra hlt
    push_neg at hlt
    have hpow_lt : ((p : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < ((3 / 2 : ℝ)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hp_pos.le _) (by omega)
    linarith
  have hinv : (p : ℝ) ^ (-(3 / 4 : ℝ)) = ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ :=
    Real.rpow_neg hp_pos.le (3 / 4 : ℝ)
  rw [hinv]
  calc
    ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ ≤ ((3 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) h32_le
    _ = 2 / 3 := by norm_num

private lemma sigmaNegThreeQuarters_le_prod_primeFactors {D : ℕ} (hD : 0 < D) :
    sigmaNegThreeQuarters D ≤
      ∏ p ∈ D.primeFactors, (1 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) := by
  induction D using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    unfold sigmaNegThreeQuarters
    simp
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp, Finset.prod_singleton]
    unfold sigmaNegThreeQuarters
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    let r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
    have hr_le : r ≤ 2 / 3 := prime_rpow_neg_three_quarters_le_two_thirds hp
    have hsum_eq :
        (∑ j ∈ Finset.range (k + 1), ((p ^ j : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) =
          ∑ j ∈ Finset.range (k + 1), r ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [r]
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_natCast ((p : ℝ) ^ (-(3 / 4 : ℝ))) j, ← Real.rpow_mul hp_pos.le,
        mul_comm (j : ℝ) (-(3 / 4 : ℝ))]
    rw [hsum_eq]
    have h1r_pos : 0 < 1 - r := by linarith
    have hprod_le : (1 - r) * (∑ j ∈ Finset.range (k + 1), r ^ j) ≤ (1 - r) * (1 + 3 * r) := by
      rw [one_sub_mul_geom_sum]
      have hrpow_nn : 0 ≤ r ^ (k + 1) := pow_nonneg hr_nn _
      nlinarith
    exact le_of_mul_le_mul_left hprod_le h1r_pos
  | coprime a b ha hb hab iha ihb =>
    rw [sigmaNegThreeQuarters_mul_of_coprime ha hb hab, Nat.primeFactors_mul ha.ne' hb.ne']
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
      have hdvd : p ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hab.gcd_eq_one] at hdvd
      exact hp.not_dvd_one hdvd
    rw [Finset.prod_union hdisj]
    have hsig_a_nn : 0 ≤ sigmaNegThreeQuarters a :=
      Finset.sum_nonneg fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _
    have hprod_b_nn : 0 ≤ ∏ p ∈ b.primeFactors, (1 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) :=
      Finset.prod_nonneg fun p _ => by
        have : 0 ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
        linarith
    exact mul_le_mul (iha ha) (ihb hb) hsig_a_nn hprod_b_nn

private lemma rpow_neg_three_quarters_le_four_mul_sub_fourth_root {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      4 * ((k : ℝ) ^ (1 / 4 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let b : ℝ := (k : ℝ) ^ (1 / 4 : ℝ)
  let a : ℝ := ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hk_pos _
  have hab : a ≤ b :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) (by norm_num)
  have hb4 : b ^ (4 : ℕ) = (k : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hk_pos.le]
    norm_num
  have ha4 : a ^ (4 : ℕ) = (k : ℝ) - 1 := by
    dsimp only [a]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hb3 : b ^ (3 : ℕ) = (k : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hk_pos.le]
    norm_num
  have h1_le : (1 : ℝ) ≤ 4 * (b - a) * (k : ℝ) ^ (3 / 4 : ℝ) := by
    have hdiff : b ^ (4 : ℕ) - a ^ (4 : ℕ) = 1 := by linarith [hb4, ha4]
    have hfac : b ^ (4 : ℕ) - a ^ (4 : ℕ) =
        (b - a) * (b ^ (3 : ℕ) + b ^ (2 : ℕ) * a + b * a ^ (2 : ℕ) + a ^ (3 : ℕ)) := by ring
    have hpoly : b ^ (3 : ℕ) + b ^ (2 : ℕ) * a + b * a ^ (2 : ℕ) + a ^ (3 : ℕ) ≤
        4 * b ^ (3 : ℕ) := by
      have h1 : b ^ (2 : ℕ) * a ≤ b ^ (3 : ℕ) := by
        rw [show b ^ (3 : ℕ) = b ^ (2 : ℕ) * b by ring]
        exact mul_le_mul_of_nonneg_left hab (sq_nonneg b)
      have h2 : a ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := pow_le_pow_left₀ ha_nn hab 2
      have h3 : b * a ^ (2 : ℕ) ≤ b ^ (3 : ℕ) := by
        rw [show b ^ (3 : ℕ) = b * b ^ (2 : ℕ) by ring]
        exact mul_le_mul_of_nonneg_left h2 hb_pos.le
      have h4 : a ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := pow_le_pow_left₀ ha_nn hab 3
      linarith
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    have hprod := mul_le_mul_of_nonneg_left hpoly hba_nn
    rw [← hfac, hdiff, hb3] at hprod
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg hk_pos.le (-(3 / 4 : ℝ)))
  have hcancel : (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hk_pos]
    norm_num
  have hr : 4 * (b - a) * (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (-(3 / 4 : ℝ)) = 4 * (b - a) := by
    rw [mul_assoc (4 * (b - a)), hcancel, mul_one]
  linarith [hmul, hr]

private lemma sum_Icc_fourth_root_diff (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K,
        ((k : ℝ) ^ (1 / 4 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) =
      (K : ℝ) ^ (1 / 4 : ℝ) := by
  induction K with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, Nat.cast_zero]
    symm
    exact Real.zero_rpow (by norm_num)
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

/-- **Uniform Subpower Divisor-Moment Bound:** for every `D ≥ 1`,
`σ_{-3/4}(D) ≤ exp(18 (log(2 D))^{1/4})`. -/
theorem sigmaNegThreeQuarters_le_exp_fourth_root_log {D : ℕ} (hD : 1 ≤ D) :
    sigmaNegThreeQuarters D ≤ Real.exp (18 * (Real.log (2 * (D : ℝ))) ^ (1 / 4 : ℝ)) := by
  let L : ℝ := Real.log (2 * (D : ℝ))
  have h2_le_2D : (2 : ℝ) ≤ 2 * (D : ℝ) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hL_ge_half : (1 / 2 : ℝ) ≤ L :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two h2_le_2D)
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL_ge_half
  have hstep1 :
      sigmaNegThreeQuarters D ≤
        Real.exp (3 * ∑ p ∈ D.primeFactors, (p : ℝ) ^ (-(3 / 4 : ℝ))) := by
    refine (sigmaNegThreeQuarters_le_prod_primeFactors hD).trans ?_
    calc
      ∏ p ∈ D.primeFactors, (1 + 3 * (p : ℝ) ^ (-(3 / 4 : ℝ)))
        ≤ ∏ p ∈ D.primeFactors, Real.exp (3 * (p : ℝ) ^ (-(3 / 4 : ℝ))) := by
          refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
          · have : 0 ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
            linarith
          · rw [add_comm]
            exact Real.add_one_le_exp _
      _ = Real.exp (3 * ∑ p ∈ D.primeFactors, (p : ℝ) ^ (-(3 / 4 : ℝ))) := by
          rw [← Real.exp_sum, Finset.mul_sum]
  refine hstep1.trans (Real.exp_le_exp.mpr ?_)
  let K : ℕ := Nat.floor L
  have hK_le_L : (K : ℝ) ≤ L := Nat.floor_le hL_pos.le
  have hL_lt_K1 : L < (K : ℝ) + 1 := Nat.lt_floor_add_one L
  have hsplit := (Finset.sum_filter_add_sum_filter_not D.primeFactors (fun p => p ≤ K)
    (fun p => (p : ℝ) ^ (-(3 / 4 : ℝ)))).symm
  rw [hsplit, mul_add]
  have hsmall :
      3 * (∑ p ∈ D.primeFactors.filter (fun p => p ≤ K), (p : ℝ) ^ (-(3 / 4 : ℝ))) ≤
        12 * L ^ (1 / 4 : ℝ) := by
    have hsub : D.primeFactors.filter (fun p => p ≤ K) ⊆ Finset.Icc 1 K := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpD, hpK⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpD).pos, hpK⟩
    have hle_Icc :
        (∑ p ∈ D.primeFactors.filter (fun p => p ≤ K), (p : ℝ) ^ (-(3 / 4 : ℝ))) ≤
          ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hle_tel :
        (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 4 * (K : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ ∑ k ∈ Finset.Icc 1 K,
              4 * ((k : ℝ) ^ (1 / 4 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
            Finset.sum_le_sum fun k hk =>
              rpow_neg_three_quarters_le_four_mul_sub_fourth_root (Finset.mem_Icc.mp hk).1
        _ = 4 * ∑ k ∈ Finset.Icc 1 K,
              ((k : ℝ) ^ (1 / 4 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = 4 * (K : ℝ) ^ (1 / 4 : ℝ) := by rw [sum_Icc_fourth_root_diff]
    have hK_rpow : (K : ℝ) ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le_L (by norm_num)
    linarith
  have hcard_le : (D.primeFactors.card : ℝ) ≤ 2 * L := by
    have h1 : 2 ^ D.primeFactors.card ≤ ∏ p ∈ D.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ D.primeFactors, p ≤ D := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
    have h3 : (2 : ℝ) ^ D.primeFactors.card ≤ 2 * (D : ℝ) := by
      have hD_cast : (2 : ℝ) ^ D.primeFactors.card ≤ (D : ℝ) := by exact_mod_cast h1.trans h2
      linarith
    have h4 : (D.primeFactors.card : ℝ) * Real.log 2 ≤ L := by
      simpa only [Real.log_pow] using Real.log_le_log (by positivity) h3
    have h5 : (D.primeFactors.card : ℝ) * (1 / 2 : ℝ) ≤ (D.primeFactors.card : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg _)
    linarith
  have hlarge :
      3 * (∑ p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K), (p : ℝ) ^ (-(3 / 4 : ℝ))) ≤
        6 * L ^ (1 / 4 : ℝ) := by
    have hp_bound : ∀ p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K),
        (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ L ^ (-(3 / 4 : ℝ)) := by
      intro p hp
      have hgt : K + 1 ≤ p := by
        have hnot := (Finset.mem_filter.mp hp).2
        omega
      have hLp : L ≤ (p : ℝ) := by
        have hK1_le : (K : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
        linarith
      exact Real.rpow_le_rpow_of_nonpos hL_pos hLp (by norm_num)
    have hcard_filt :
        ((D.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) ≤ 2 * L := by
      have hc : (D.primeFactors.filter (fun p => ¬ p ≤ K)).card ≤ D.primeFactors.card :=
        Finset.card_filter_le _ _
      exact (by exact_mod_cast hc : ((D.primeFactors.filter _).card : ℝ) ≤ _).trans hcard_le
    have hL_pow : L * L ^ (-(3 / 4 : ℝ)) = L ^ (1 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]
      norm_num
    have hsum_le :
        (∑ p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K), (p : ℝ) ^ (-(3 / 4 : ℝ))) ≤
          2 * L ^ (1 / 4 : ℝ) := by
      calc
        ∑ p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K), (p : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ ∑ _p ∈ D.primeFactors.filter (fun p => ¬ p ≤ K), L ^ (-(3 / 4 : ℝ)) :=
            Finset.sum_le_sum hp_bound
        _ = ((D.primeFactors.filter (fun p => ¬ p ≤ K)).card : ℝ) * L ^ (-(3 / 4 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * L) * L ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_filt (Real.rpow_nonneg hL_pos.le _)
        _ = 2 * L ^ (1 / 4 : ℝ) := by rw [mul_assoc, hL_pow]
    linarith
  linarith

#print axioms modularProductRectangleDensity_mul_eq_rowDensity
#print axioms dilationRowDensityBaseReal_coe
#print axioms dilationRowDensityReal_coe_one
#print axioms sigmaNegOne_ge_one_add_inv
#print axioms totient_div_mul_eq_moebius_coprime_sum
#print axioms abs_sum_rowDensity_sub_mainTerm_le
#print axioms tendsto_unitFibreRowDensity_mean
#print axioms abs_sum_unpuncturedRowDensity_one_sub_le
#print axioms tendsto_unpuncturedRowDensity_one_mean
#print axioms sigmaNegThreeQuarters_le_exp_fourth_root_log

end
end GaloisForLFunctions.Goldbach.Dilation
