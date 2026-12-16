import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.CriticalLineAndCubicCoalescedCore
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DegreeDCoherentTraceJetAndSub69993Propagation

/-!
# Single-Exponential Shifted-Eta-Derivative Trace Law, High-Damping All-Multiplicity Concentration, and Trans-Node Polynomial Saddle Divergence

This module resolves the analytical dichotomy between continuum single-exponential damping,
finite-degree single-node coalesced polynomials `coalescedFilter m d (α / d)`, and multi-node
antiderivative filters on Route TTB:

1. **Exact single-exponential shifted-eta-derivative trace law
   (`expCoalescedTrace_eq_shifted_iteratedDeriv_add_shift`)**:
   for every `m : ℕ`, `α ≥ 0`, and `s ∈ ℂ` with `0 < Re s`, damping the adjacent-shell weight by
   `(log(2n + 2))^m (2n + 2)^{-α}` collapses the infinite Taylor–eta jet at `s` into a **single**
   `m`-th derivative at the horizontally shifted point `s + α`:
   `expCoalescedTrace m α s = (-1)^m η₂^{(m)}(s + α) + expOddShiftSeries m α s`.

2. **Height-uniform high-damping all-multiplicity concentration (`α → +∞`)
   (`exists_highDamping_expCoalesced_concentration_every_multiplicity`)**:
   for every `σ₀ > 0`, `m ≥ 1`, and `ε > 0`, there exists `α₀ ≥ 1` such that across **all** `α ≥ α₀`
   and **all** `s ∈ ℂ` with `σ₀ ≤ Re s`, rescaling by `2^α / (log 2)^m` concentrates
   `expOddShiftSeries m α s` within `ε` of `1` and `expCoalescedTrace m α s` within `ε ‖s‖` of
   `1 - 2^{-s}` — demonstrating that unbounded single-exponential damping concentrates for all
   `m ≥ 1` by translating `η₂^{(m)}` out of the critical strip to `s + α → +∞`.

3. **Trans-node convexity and exponential saddle divergence of single-node polynomials
   (`singleNode_polynomial_tail_exponential_lower_bound`,
   `tendsto_singleNode_polynomial_tail_ratio_atTop`,
   `criticalLine_singleNode_tail_ratio_atTop_of_ge_three`)**:
   for the finite-degree single-node polynomial approximants `P_d = coalescedFilter m d (α / d)`
   (which evaluate the Taylor–eta jet at `s` itself while converging coefficient-wise to
   `(X + log 2)^m e^{-α(X + log 2)}`), whenever `1 < α * exp (-σ₀ - σ₀ / α)` (in particular for
   every `α ≥ 3` on the critical line `σ₀ = 1 / 2`), convexity of `x ↦ ((α / d) log x - 1)^d` on
   `[e^{d / α}, e^{d / α + d - 1}]` forces the tail-to-lead ratio
   `(∑'_{k=0}^∞ ‖oddPolyShiftTerm P_d σ₀ (k + 1)‖) / ‖oddPolyShiftTerm P_d σ₀ 0‖`
   to diverge exponentially to `+∞` as `d → ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet

open Complex Filter Set MeasureTheory Finset
open scoped Topology BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Exact Single-Exponential Shifted-Eta-Derivative Trace Law -/

/-- `n`-th adjacent-shell summand weighted by `(log(2n + 2))^m (2n + 2)^{-α}`. -/
def expCoalescedTraceTerm (m : ℕ) (α : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  ((((Real.log ((2 * n + 2 : ℕ) : ℝ)) ^ m * ((2 * n + 2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
    ((((2 * n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((2 * n + 2 : ℕ) : ℝ) : ℂ) ^ (-s))

/-- Single-exponential adjacent-shell trace `∑'_{n=0}^∞ expCoalescedTraceTerm m α s n`. -/
def expCoalescedTrace (m : ℕ) (α : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, expCoalescedTraceTerm m α s n

/-- `k`-th shifted odd-harmonic summand for the continuum profile `u^m e^{-α u}`. -/
def expOddShiftTerm (m : ℕ) (α : ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  ((((Real.log ((2 * k + 2 : ℕ) : ℝ)) ^ m * ((2 * k + 2 : ℕ) : ℝ) ^ (-α) -
      (Real.log ((2 * k + 1 : ℕ) : ℝ)) ^ m * ((2 * k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ)) *
    (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s)

/-- Single-exponential shifted odd-harmonic series `∑'_{k=0}^∞ expOddShiftTerm m α s k`. -/
def expOddShiftSeries (m : ℕ) (α : ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, expOddShiftTerm m α s k

private lemma expCoalescedTraceTerm_eq_add (m : ℕ) (α : ℝ) (s : ℂ) (k : ℕ) :
    expCoalescedTraceTerm m α s k =
      (-1 : ℂ) ^ m * pairedEtaIterSummand m (s + (α : ℂ)) k +
        expOddShiftTerm m α s k := by
  unfold expCoalescedTraceTerm pairedEtaIterSummand expOddShiftTerm
  have h1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  have h1_ne : (((2 * k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1_pos.ne'
  have h2_ne : (((2 * k + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2_pos.ne'
  have hp1 : (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-(s + (α : ℂ))) =
      ((((2 * k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) * (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    rw [show -(s + (α : ℂ)) = -(α : ℂ) + -s by ring, Complex.cpow_add _ _ h1_ne,
      ← Complex.ofReal_neg, Complex.ofReal_cpow h1_pos.le]
  have hp2 : (((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-(s + (α : ℂ))) =
      ((((2 * k + 2 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) * (((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    rw [show -(s + (α : ℂ)) = -(α : ℂ) + -s by ring, Complex.cpow_add _ _ h2_ne,
      ← Complex.ofReal_neg, Complex.ofReal_cpow h2_pos.le]
  have hneg1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hp1, hp2, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, mul_sub,
    ← mul_assoc ((-1 : ℂ) ^ m) ((-1 : ℂ) ^ m), ← mul_assoc ((-1 : ℂ) ^ m) ((-1 : ℂ) ^ m),
    hneg1]
  ring

private lemma summable_expCoalescedTraceTerm (m : ℕ) {α : ℝ} (hα : 0 ≤ α)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (expCoalescedTraceTerm m α s) := by
  set δ : ℝ := s.re / 2
  have hδ : 0 < δ := half_pos hs
  set η : ℝ := δ / (2 * ((m + 1 : ℕ) : ℝ))
  have hη : 0 < η := div_pos hδ (by positivity)
  set C_lg : ℝ := (1 / η) ^ m * (2 : ℝ) ^ (δ / 2) * ‖s‖
  have hbase : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ (1 + δ / 2))⁻¹) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (1 + δ / 2)).mpr (by linarith)
    refine h.congr fun n => ?_
    rw [abs_of_nonneg (by positivity), one_div]
  have hodd : Summable (fun n : ℕ => C_lg * ((((2 * n + 1 : ℕ) : ℝ) ^ (1 + δ / 2)))⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((((2 * n + 1 : ℕ) : ℝ) ^ (1 + δ / 2)))⁻¹) := by
      simpa [Function.comp_def] using
        hbase.comp_injective (i := fun n : ℕ => 2 * n)
          (fun a b h => Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h)
    exact h1.mul_left C_lg
  refine Summable.of_norm_bounded hodd fun n => ?_
  unfold expCoalescedTraceTerm
  have h1_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < ((2 * n + 2 : ℕ) : ℝ) := by positivity
  have h1_ge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  have h2_ge1 : (1 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  have hlg_nn : 0 ≤ Real.log ((2 * n + 2 : ℕ) : ℝ) := Real.log_nonneg h2_ge1
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlg_nn m) (Real.rpow_nonneg h2_pos.le _))]
  have hpair : ‖(((2 * n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((2 * n + 2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((2 * n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
    RiemannGaussian.norm_pairedEtaCoreSummand_le hs n
  have hrp_α : ((2 * n + 2 : ℕ) : ℝ) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h2_ge1 (by linarith)
  have hlg_pow : (Real.log ((2 * n + 2 : ℕ) : ℝ)) ^ m ≤
      (1 / η) ^ m * (2 : ℝ) ^ (δ / 2) * ((2 * n + 1 : ℕ) : ℝ) ^ (δ / 2) := by
    have hub : Real.log ((2 * n + 2 : ℕ) : ℝ) ≤ (1 / η) * ((2 * n + 2 : ℕ) : ℝ) ^ η := by
      have hb := Real.log_le_rpow_div h2_pos.le hη
      linarith [one_div_mul_eq_div η (((2 * n + 2 : ℕ) : ℝ) ^ η)]
    have hm_le : (m : ℝ) * η ≤ δ / 2 := by
      dsimp only [η]
      have hm_lt : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
      have hdiv : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hm_lt
      nlinarith [show (m : ℝ) * (δ / (2 * ((m + 1 : ℕ) : ℝ))) =
        (δ / 2) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) by ring]
    have h2le : ((2 * n + 2 : ℕ) : ℝ) ≤ 2 * ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * n + 2 ≤ 2 * (2 * n + 1))
    calc (Real.log ((2 * n + 2 : ℕ) : ℝ)) ^ m
        ≤ ((1 / η) * ((2 * n + 2 : ℕ) : ℝ) ^ η) ^ m := pow_le_pow_left₀ hlg_nn hub m
      _ = (1 / η) ^ m * ((2 * n + 2 : ℕ) : ℝ) ^ ((m : ℝ) * η) := by
          rw [mul_pow, ← Real.rpow_natCast (((2 * n + 2 : ℕ) : ℝ) ^ η) m,
            ← Real.rpow_mul h2_pos.le, mul_comm η (m : ℝ)]
      _ ≤ (1 / η) ^ m * ((2 * n + 2 : ℕ) : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2_ge1 hm_le) (by positivity)
      _ ≤ (1 / η) ^ m * (2 * ((2 * n + 1 : ℕ) : ℝ)) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2_pos.le h2le (by positivity)) (by positivity)
      _ = (1 / η) ^ m * (2 : ℝ) ^ (δ / 2) * ((2 * n + 1 : ℕ) : ℝ) ^ (δ / 2) := by
          rw [Real.mul_rpow zero_le_two h1_pos.le]; ring
  calc ((Real.log ((2 * n + 2 : ℕ) : ℝ)) ^ m * ((2 * n + 2 : ℕ) : ℝ) ^ (-α)) *
          ‖(((2 * n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((2 * n + 2 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      ≤ (((1 / η) ^ m * (2 : ℝ) ^ (δ / 2) * ((2 * n + 1 : ℕ) : ℝ) ^ (δ / 2)) * 1) *
          (‖s‖ * ((2 * n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) :=
        mul_le_mul (mul_le_mul hlg_pow hrp_α (by positivity) (by positivity))
          hpair (norm_nonneg _) (by positivity)
    _ = C_lg * (((2 * n + 1 : ℕ) : ℝ) ^ (δ / 2) * ((2 * n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) := by
        dsimp only [C_lg]; ring
    _ ≤ C_lg * ((((2 * n + 1 : ℕ) : ℝ) ^ (1 + δ / 2)))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [C_lg]; positivity)
        rw [← Real.rpow_add h1_pos, ← Real.rpow_neg h1_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le h1_ge1 (by dsimp only [δ]; linarith)

/-- **Exact Single-Exponential Shifted-Eta-Derivative Trace Law:**
for every `m : ℕ`, `α ≥ 0`, and `s ∈ ℂ` with `0 < Re s`, both `expCoalescedTraceTerm m α s` and
`expOddShiftTerm m α s` are summable, and
`expCoalescedTrace m α s = (-1)^m * iteratedDeriv m pairedEtaCore (s + α) + expOddShiftSeries m α s`. -/
theorem expCoalescedTrace_eq_shifted_iteratedDeriv_add_shift
    (m : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} (hs : 0 < s.re) :
    Summable (expCoalescedTraceTerm m α s) ∧
      Summable (expOddShiftTerm m α s) ∧
      expCoalescedTrace m α s =
        (-1 : ℂ) ^ m * iteratedDeriv m RiemannGaussian.pairedEtaCore (s + (α : ℂ)) +
          expOddShiftSeries m α s := by
  have hsum_tr := summable_expCoalescedTraceTerm m hα hs
  have hsα : 0 < (s + (α : ℂ)).re := by simp; linarith
  have heta := (hasSum_pairedEtaIterSummand_iteratedDeriv m hsα).mul_left ((-1 : ℂ) ^ m)
  have hshift_has : HasSum (expOddShiftTerm m α s)
      (expCoalescedTrace m α s -
        (-1 : ℂ) ^ m * iteratedDeriv m RiemannGaussian.pairedEtaCore (s + (α : ℂ))) := by
    refine (hsum_tr.hasSum.sub heta).congr_fun fun k => ?_
    have hid := expCoalescedTraceTerm_eq_add m α s k
    linear_combination hid
  refine ⟨hsum_tr, hshift_has.summable, ?_⟩
  unfold expOddShiftSeries
  rw [hshift_has.tsum_eq]
  ring

/-! ### Part 2: Height-Uniform High-Damping All-Multiplicity Concentration (`α → +∞`) -/

private lemma integrableOn_pow_mul_exp_neg_Ioi' (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(c * t))) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := c)
    (by have := n.cast_nonneg (α := ℝ); linarith) le_rfl hc
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

private lemma alpha_mul_two_div_three_rpow_le {α : ℝ} (hα : 1 ≤ α) :
    α * ((2 : ℝ) / 3) ^ α ≤ (2 / (Real.log (3 / 2)) ^ 2) / α := by
  have h32 : (1 : ℝ) < 3 / 2 := by norm_num
  have hlg_pos : 0 < Real.log (3 / 2) := Real.log_pos h32
  have hu_nn : 0 ≤ α * Real.log (3 / 2) := by positivity
  have hquad : (α * Real.log (3 / 2)) ^ 2 / 2 ≤ Real.exp (α * Real.log (3 / 2)) := by
    have hq := Real.quadratic_le_exp_of_nonneg hu_nn
    linarith
  have hexp_eq : Real.exp (α * Real.log (3 / 2)) = ((3 : ℝ) / 2) ^ α := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hexp_eq] at hquad
  have hinv_eq : ((2 : ℝ) / 3) ^ α = (((3 : ℝ) / 2) ^ α)⁻¹ := by
    rw [← Real.inv_rpow (by norm_num)]
    congr 1; norm_num
  rw [hinv_eq, ← div_eq_mul_inv]
  have hden_pos : 0 < (α * Real.log (3 / 2)) ^ 2 / 2 := by positivity
  calc α / ((3 : ℝ) / 2) ^ α
      ≤ α / ((α * Real.log (3 / 2)) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hquad
    _ = (2 / (Real.log (3 / 2)) ^ 2) / α := by
        have hα_ne : α ≠ 0 := by linarith
        have hlg_ne : Real.log (3 / 2) ≠ 0 := hlg_pos.ne'
        field_simp [hα_ne, hlg_ne]

/-- **Height-Uniform High-Damping All-Multiplicity Concentration (`α → +∞`):**
for every `σ₀ > 0`, `m ≥ 1`, and `ε > 0`, there exists `α₀ ≥ 1` such that across **all** `α ≥ α₀`
and **all** `s ∈ ℂ` with `σ₀ ≤ Re s`:
1. `‖((2^α / (log 2)^m : ℝ) : ℂ) * expOddShiftSeries m α s - 1‖ < ε`
   (so `(1 - ε) (log 2)^m 2^{-α} < Re(expOddShiftSeries m α s)` height-uniformly),
2. `‖((2^α / (log 2)^m : ℝ) : ℂ) * expCoalescedTrace m α s - (1 - 2^{-s})‖ ≤ ε * ‖s‖`, and
3. `‖((2^α / (log 2)^m : ℝ) : ℂ) * ((-1)^m * η₂^{(m)}(s + α)) - (-2^{-s})‖ < ε * (1 + ‖s‖)`. -/
theorem exists_highDamping_expCoalesced_concentration_every_multiplicity
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {m : ℕ} (hm1 : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : ℝ, 1 ≤ α₀ ∧
      ∀ {α : ℝ}, α₀ ≤ α → ∀ {s : ℂ}, σ₀ ≤ s.re →
        ‖(((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expOddShiftSeries m α s - 1‖ < ε ∧
        (1 - ε) * ((Real.log 2) ^ m * (2 : ℝ) ^ (-α)) < (expOddShiftSeries m α s).re ∧
        ‖(((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expCoalescedTrace m α s -
            (1 - (2 : ℂ) ^ (-s))‖ ≤ ε * ‖s‖ ∧
        ‖(((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) *
            ((-1 : ℂ) ^ m * iteratedDeriv m RiemannGaussian.pairedEtaCore (s + (α : ℂ))) -
            (-(2 : ℂ) ^ (-s))‖ < ε * (1 + ‖s‖) := by
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1σ_pos : 0 < 1 + σ₀ := by linarith
  have hint1 := integrableOn_pow_mul_exp_neg_Ioi' (m - 1) h1σ_pos
  have hint2 := integrableOn_pow_mul_exp_neg_Ioi' m h1σ_pos
  set I₁ : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (m - 1) * Real.exp (-((1 + σ₀) * t))
  set I₂ : ℝ := ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-((1 + σ₀) * t))
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) =>
    mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) =>
    mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le
  have hsum_tr_tail : Summable (fun n : ℕ =>
      (Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m * (((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ)) *
        (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1)))) := by
    set η : ℝ := σ₀ / (2 * ((m + 1 : ℕ) : ℝ))
    have hη : 0 < η := div_pos hσ₀ (by positivity)
    have hbase : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ (1 + σ₀ / 2))⁻¹) := by
      have h := (Real.summable_one_div_nat_add_rpow 1 (1 + σ₀ / 2)).mpr (by linarith)
      refine h.congr fun k => ?_; rw [abs_of_nonneg (by positivity), one_div]
    have hodd : Summable (fun n : ℕ =>
        ((1 / η) ^ m * (2 : ℝ) ^ (σ₀ / 2)) *
          ((((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (1 + σ₀ / 2)))⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (1 + σ₀ / 2)))⁻¹) := by
        simpa [Function.comp_def] using
          hbase.comp_injective (i := fun n : ℕ => 2 * (n + 1))
            (fun a b h => Nat.succ.inj (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h))
      exact h1.mul_left _
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hodd
    · have h2_ge1 : (1 : ℝ) ≤ ((2 * (n + 1) + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (n + 1) + 2)
      positivity [Real.log_nonneg h2_ge1]
    · have h1_pos : (0 : ℝ) < ((2 * (n + 1) + 1 : ℕ) : ℝ) := by positivity
      have h2_pos : (0 : ℝ) < ((2 * (n + 1) + 2 : ℕ) : ℝ) := by positivity
      have h1_ge1 : (1 : ℝ) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (n + 1) + 1)
      have h2_ge1 : (1 : ℝ) ≤ ((2 * (n + 1) + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (n + 1) + 2)
      have hub : Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ) ≤
          (1 / η) * ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ η := by
        have hb := Real.log_le_rpow_div h2_pos.le hη
        linarith [one_div_mul_eq_div η (((2 * (n + 1) + 2 : ℕ) : ℝ) ^ η)]
      have hm_le : (m : ℝ) * η ≤ σ₀ / 2 := by
        dsimp only [η]
        have hm_lt : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
        have hdiv : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hm_lt
        nlinarith [show (m : ℝ) * (σ₀ / (2 * ((m + 1 : ℕ) : ℝ))) =
          (σ₀ / 2) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) by ring]
      have h2le : ((2 * (n + 1) + 2 : ℕ) : ℝ) ≤ 2 * ((2 * (n + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (n + 1) + 2 ≤ 2 * (2 * (n + 1) + 1))
      have hlg_pow : (Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m ≤
          (1 / η) ^ m * (2 : ℝ) ^ (σ₀ / 2) * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (σ₀ / 2) := by
        calc (Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m
            ≤ ((1 / η) * ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ η) ^ m :=
              pow_le_pow_left₀ (Real.log_nonneg h2_ge1) hub m
          _ = (1 / η) ^ m * ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ ((m : ℝ) * η) := by
              rw [mul_pow, ← Real.rpow_natCast _ m, ← Real.rpow_mul h2_pos.le, mul_comm η (m : ℝ)]
          _ ≤ (1 / η) ^ m * ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (σ₀ / 2) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2_ge1 hm_le) (by positivity)
          _ ≤ (1 / η) ^ m * (2 * ((2 * (n + 1) + 1 : ℕ) : ℝ)) ^ (σ₀ / 2) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2_pos.le h2le (by positivity)) (by positivity)
          _ = (1 / η) ^ m * (2 : ℝ) ^ (σ₀ / 2) * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (σ₀ / 2) := by
              rw [Real.mul_rpow zero_le_two h1_pos.le]; ring
      have hrp_m1 : ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h2_ge1 (by norm_num)
      calc (Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m *
              (((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ)) *
              (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1)))
          ≤ (((1 / η) ^ m * (2 : ℝ) ^ (σ₀ / 2) *
                ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (σ₀ / 2)) * 1) *
              (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1))) :=
            mul_le_mul (mul_le_mul hlg_pow hrp_m1 (by positivity) (by positivity))
              le_rfl (by positivity) (by positivity)
        _ = ((1 / η) ^ m * (2 : ℝ) ^ (σ₀ / 2)) *
              (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (σ₀ / 2) *
                ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1))) := by ring
        _ ≤ ((1 / η) ^ m * (2 : ℝ) ^ (σ₀ / 2)) *
              ((((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (1 + σ₀ / 2)))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_add h1_pos, ← Real.rpow_neg h1_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le h1_ge1 (by linarith)
  set S_tr : ℝ := ∑' n : ℕ,
    (Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m * (((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ)) *
      (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1)))
  have hStr_nn : 0 ≤ S_tr := tsum_nonneg fun n => by
    have h2_ge1 : (1 : ℝ) ≤ ((2 * (n + 1) + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (n + 1) + 2)
    positivity [Real.log_nonneg h2_ge1]
  set C_all : ℝ := (3 / (Real.log 2) ^ m) * ((2 : ℝ) ^ σ₀ * ((m : ℝ) * I₁ + I₂) + S_tr) + 1
  have hCall_pos : 0 < C_all := by dsimp only [C_all]; positivity
  set α₀ : ℝ := max 1 ((2 * C_all / (Real.log (3 / 2)) ^ 2) / ε + 1)
  refine ⟨α₀, le_max_left _ _, fun {α} hα {s} hs => ?_⟩
  have hα1 : 1 ≤ α := (le_max_left _ _).trans hα
  have hα_big : (2 * C_all / (Real.log (3 / 2)) ^ 2) / ε + 1 ≤ α := (le_max_right _ _).trans hα
  have hs0 : 0 < s.re := lt_of_lt_of_le hσ₀ hs
  obtain ⟨hsum_tr, hsum_sh, hlaw⟩ :=
    expCoalescedTrace_eq_shifted_iteratedDeriv_add_shift m (by linarith : 0 ≤ α) hs0
  have hsmall_rate : C_all * (α * ((2 : ℝ) / 3) ^ α) < ε := by
    have h1 := mul_le_mul_of_nonneg_left (alpha_mul_two_div_three_rpow_le hα1) hCall_pos.le
    have h2 : C_all * ((2 / (Real.log (3 / 2)) ^ 2) / α) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      have hstrict : (2 * C_all / (Real.log (3 / 2)) ^ 2) / ε < α := by linarith
      have := (div_lt_iff₀ hε).mp hstrict
      linarith [show C_all * (2 / (Real.log (3 / 2)) ^ 2) = 2 * C_all / (Real.log (3 / 2)) ^ 2 by ring]
    exact lt_of_le_of_lt h1 h2
  -- 1. `expOddShiftSeries` concentration:
  have hk0_sh : expOddShiftTerm m α s 0 = (((Real.log 2) ^ m * (2 : ℝ) ^ (-α) : ℝ) : ℂ) := by
    unfold expOddShiftTerm
    simp [zero_pow (by omega : m ≠ 0)]
  have htail_sh_le :
      (∑' k : ℕ, ‖expOddShiftTerm m α s (k + 1)‖) ≤
        3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α * ((m : ℝ) * I₁ + I₂) := by
    have hcont_dom : Continuous (fun t : ℝ =>
        ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t))) :=
      (((continuous_pow (m - 1)).const_mul (m : ℝ)).add (continuous_pow m)).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))
    refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun K => ?_
    calc ∑ k ∈ Finset.range K, ‖expOddShiftTerm m α s (k + 1)‖
        ≤ ∑ k ∈ Finset.range K,
            (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
              ∫ t in Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ)..
                Real.log ((2 * (k + 2) + 1 : ℕ) : ℝ),
                ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          set k' : ℕ := k + 1
          set u₁ : ℝ := Real.log ((2 * k' + 1 : ℕ) : ℝ)
          set u₂ : ℝ := Real.log ((2 * k' + 2 : ℕ) : ℝ)
          set u₃ : ℝ := Real.log ((2 * (k + 2) + 1 : ℕ) : ℝ)
          have hk1_pos : (0 : ℝ) < ((2 * k' + 1 : ℕ) : ℝ) := by positivity
          have hk2_pos : (0 : ℝ) < ((2 * k' + 2 : ℕ) : ℝ) := by positivity
          have hk1_ge3 : (3 : ℝ) ≤ ((2 * k' + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 3 ≤ 2 * k' + 1)
          have hu1_ge_lg3 : Real.log 3 ≤ u₁ := Real.log_le_log (by norm_num) hk1_ge3
          have hu1_nn : 0 ≤ u₁ := le_trans (Real.log_pos (by norm_num)).le hu1_ge_lg3
          have hu12 : u₁ ≤ u₂ := Real.log_le_log hk1_pos
            (by exact_mod_cast (by omega : 2 * k' + 1 ≤ 2 * k' + 2))
          have hu23 : u₂ ≤ u₃ := Real.log_le_log hk2_pos
            (by exact_mod_cast (by omega : 2 * k' + 2 ≤ 2 * (k + 2) + 1))
          unfold expOddShiftTerm
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hk1_pos, Complex.neg_re]
          have hrp_s : ((2 * k' + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          let f : ℝ → ℝ := fun t => t ^ m * Real.exp (-(α * t))
          let f' : ℝ → ℝ := fun t =>
            ((m : ℝ) * t ^ (m - 1) - α * t ^ m) * Real.exp (-(α * t))
          have hf_eq1 : (Real.log ((2 * k' + 1 : ℕ) : ℝ)) ^ m *
              ((2 * k' + 1 : ℕ) : ℝ) ^ (-α) = f u₁ := by
            dsimp only [f, u₁]
            rw [Real.rpow_def_of_pos hk1_pos]; congr 2; ring
          have hf_eq2 : (Real.log ((2 * k' + 2 : ℕ) : ℝ)) ^ m *
              ((2 * k' + 2 : ℕ) : ℝ) ^ (-α) = f u₂ := by
            dsimp only [f, u₂]
            rw [Real.rpow_def_of_pos hk2_pos]; congr 2; ring
          have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
            dsimp only [f, f']
            have hd1 : HasDerivAt (fun x : ℝ => x ^ m) ((m : ℝ) * t ^ (m - 1)) t := by
              simpa using hasDerivAt_pow m t
            have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-(α * x)))
                ((-α) * Real.exp (-(α * t))) t := by
              have h := (((hasDerivAt_id' t).const_mul α).neg).exp
              exact h.congr_deriv (by simp; ring)
            exact (hd1.mul hd2).congr_deriv (by ring)
          have hf_cont' : Continuous f' :=
            (((continuous_pow (m - 1)).const_mul _).sub ((continuous_pow m).const_mul _)).mul
              (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))
          rw [hf_eq1, hf_eq2,
            ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf_deriv t)
              (hf_cont'.intervalIntegrable u₁ u₂)]
          have habs_int : |∫ t in u₁..u₂, f' t| ≤
              ∫ t in u₁..u₂,
                3 * (3 : ℝ) ^ (-α) * α * (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-t)) := by
            refine (intervalIntegral.abs_integral_le_integral_abs hu12).trans ?_
            refine intervalIntegral.integral_mono_on (μ := volume) hu12
              (hf_cont'.abs.intervalIntegrable _ _)
              ((((((continuous_pow (m - 1)).const_mul _).add (continuous_pow m)).mul
                (Real.continuous_exp.comp continuous_neg)).const_mul _).intervalIntegrable _ _)
              fun t ht => ?_
            dsimp only [f']
            have ht_nn : 0 ≤ t := hu1_nn.trans ht.1
            have ht_lg3 : Real.log 3 ≤ t := hu1_ge_lg3.trans ht.1
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have habs_poly : |(m : ℝ) * t ^ (m - 1) - α * t ^ m| ≤
                α * ((m : ℝ) * t ^ (m - 1) + t ^ m) := by
              have h1 := abs_sub ((m : ℝ) * t ^ (m - 1)) (α * t ^ m)
              rw [abs_of_nonneg (by positivity [ht_nn]), abs_of_nonneg (by positivity [ht_nn])] at h1
              have hmt : 0 ≤ (m : ℝ) * t ^ (m - 1) := by positivity [ht_nn]
              nlinarith
            have hexp_split : Real.exp (-(α * t)) ≤ 3 * (3 : ℝ) ^ (-α) * Real.exp (-t) := by
              have hrew : -(α * t) = -((α - 1) * t) + (-t) := by ring
              rw [hrew, Real.exp_add]
              have hle3 : Real.exp (-((α - 1) * t)) ≤ 3 * (3 : ℝ) ^ (-α) := by
                have h3 : 3 * (3 : ℝ) ^ (-α) = Real.exp (-((α - 1) * Real.log 3)) := by
                  rw [Real.rpow_def_of_pos (by norm_num),
                    show -((α - 1) * Real.log 3) = Real.log 3 + Real.log 3 * (-α) by ring,
                    Real.exp_add, Real.exp_log (by norm_num)]
                rw [h3]
                exact Real.exp_le_exp.mpr (by nlinarith)
              exact mul_le_mul_of_nonneg_right hle3 (Real.exp_pos _).le
            calc |(m : ℝ) * t ^ (m - 1) - α * t ^ m| * Real.exp (-(α * t))
                ≤ (α * ((m : ℝ) * t ^ (m - 1) + t ^ m)) * (3 * (3 : ℝ) ^ (-α) * Real.exp (-t)) :=
                  mul_le_mul habs_poly hexp_split (Real.exp_pos _).le (by positivity [ht_nn])
              _ = 3 * (3 : ℝ) ^ (-α) * α * (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-t)) := by ring
          have hstep1 : |∫ t in u₁..u₂, f' t| * ((2 * k' + 1 : ℕ) : ℝ) ^ (-s.re) ≤
              (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
                ∫ t in u₁..u₂,
                  ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t)) := by
            calc |∫ t in u₁..u₂, f' t| * ((2 * k' + 1 : ℕ) : ℝ) ^ (-s.re)
                ≤ (∫ t in u₁..u₂,
                    3 * (3 : ℝ) ^ (-α) * α * (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-t))) *
                    ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) :=
                  mul_le_mul habs_int hrp_s (by positivity) (le_trans (abs_nonneg _) habs_int)
              _ = ∫ t in u₁..u₂, ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) *
                    (3 * (3 : ℝ) ^ (-α) * α * (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-t))) := by
                  rw [mul_comm, ← intervalIntegral.integral_const_mul]
              _ ≤ ∫ t in u₁..u₂, (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
                    (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t))) := by
                  refine intervalIntegral.integral_mono_on (μ := volume) hu12
                    (((((((continuous_pow (m - 1)).const_mul _).add (continuous_pow m)).mul
                      (Real.continuous_exp.comp continuous_neg)).const_mul _).const_mul _).intervalIntegrable _ _)
                    ((hcont_dom.const_mul _).intervalIntegrable _ _) fun t ht => ?_
                  have ht_nn : 0 ≤ t := hu1_nn.trans ht.1
                  have hexp_u2 : Real.exp t ≤ 2 * ((2 * k' + 1 : ℕ) : ℝ) := by
                    calc Real.exp t ≤ Real.exp u₂ := Real.exp_le_exp.mpr ht.2
                      _ = ((2 * k' + 2 : ℕ) : ℝ) := Real.exp_log hk2_pos
                      _ ≤ 2 * ((2 * k' + 1 : ℕ) : ℝ) := by
                          exact_mod_cast (by omega : 2 * k' + 2 ≤ 2 * (2 * k' + 1))
                  have hrpow_t : ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) ≤
                      (2 : ℝ) ^ σ₀ * Real.exp (-(σ₀ * t)) := by
                    calc ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀)
                        ≤ (Real.exp t / 2) ^ (-σ₀) :=
                          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
                      _ = (2 : ℝ) ^ σ₀ * Real.exp (-(σ₀ * t)) := by
                          rw [Real.div_rpow (Real.exp_pos t).le zero_le_two,
                            ← Real.exp_mul, Real.rpow_neg zero_le_two, div_inv_eq_mul]
                          ring_nf
                  have hexp_comb : Real.exp (-(σ₀ * t)) * Real.exp (-t) =
                      Real.exp (-((1 + σ₀) * t)) := by
                    rw [← Real.exp_add]; congr 1; ring
                  calc ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) *
                          (3 * (3 : ℝ) ^ (-α) * α * (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-t)))
                      ≤ ((2 : ℝ) ^ σ₀ * Real.exp (-(σ₀ * t))) *
                          (3 * (3 : ℝ) ^ (-α) * α * (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-t))) :=
                        mul_le_mul_of_nonneg_right hrpow_t (by positivity [ht_nn])
                    _ = (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
                          (((m : ℝ) * t ^ (m - 1) + t ^ m) * (Real.exp (-(σ₀ * t)) * Real.exp (-t))) := by ring
                    _ = (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
                          (((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t))) := by rw [hexp_comb]
              _ = (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
                    ∫ t in u₁..u₂,
                      ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t)) :=
                  intervalIntegral.integral_const_mul _ _
          refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [← sub_nonneg, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hcont_dom.intervalIntegrable u₁ u₂) (hcont_dom.intervalIntegrable u₂ u₃),
            add_sub_cancel_left]
          exact intervalIntegral.integral_nonneg hu23 fun t ht => by
            have ht_nn : 0 ≤ t := (hu1_nn.trans hu12).trans ht.1
            positivity [ht_nn]
      _ = (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
            ∫ t in Real.log 3..Real.log ((2 * (K + 1) + 1 : ℕ) : ℝ),
              ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t)) := by
          rw [← Finset.mul_sum]
          congr 1
          have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (a := fun k : ℕ => Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ)) (n := K)
            (fun k _ => hcont_dom.intervalIntegrable _ _)
          simpa only [show ((2 * (0 + 1) + 1 : ℕ) : ℝ) = 3 by norm_num] using hadj
      _ ≤ (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α) *
            ∫ t in Ioi (0 : ℝ),
              ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle_end : Real.log 3 ≤ Real.log ((2 * (K + 1) + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * (K + 1) + 1))
          have hint_all : IntegrableOn
              (fun t : ℝ => ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t)))
              (Ioi (0 : ℝ)) :=
            ((hint1.const_mul (m : ℝ)).add hint2).congr_fun (fun t _ => by ring) measurableSet_Ioi
          rw [intervalIntegral.integral_of_le hle_end]
          refine setIntegral_mono_set hint_all ?_
            (LE.le.eventuallyLE
              (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (Real.log_pos (by norm_num)).le)))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          positivity [ht.le]
      _ = 3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α * ((m : ℝ) * I₁ + I₂) := by
          have hint_eq : (∫ t in Ioi (0 : ℝ),
              ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t))) =
              (m : ℝ) * I₁ + I₂ := by
            have hcongr : (∫ t in Ioi (0 : ℝ),
                ((m : ℝ) * t ^ (m - 1) + t ^ m) * Real.exp (-((1 + σ₀) * t))) =
                ∫ t in Ioi (0 : ℝ),
                  ((m : ℝ) * (t ^ (m - 1) * Real.exp (-((1 + σ₀) * t))) +
                    t ^ m * Real.exp (-((1 + σ₀) * t))) :=
              setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
            rw [hcongr, MeasureTheory.integral_add (hint1.const_mul _) hint2,
              MeasureTheory.integral_const_mul]
          rw [hint_eq]; ring
  have h23_pow : (2 : ℝ) ^ α * (3 : ℝ) ^ (-α) = ((2 : ℝ) / 3) ^ α := by
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
      Real.div_rpow zero_le_two (by norm_num)]
  have hsh_close :
      ‖(((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expOddShiftSeries m α s - 1‖ < ε := by
    have hsplit : expOddShiftSeries m α s =
        (((Real.log 2) ^ m * (2 : ℝ) ^ (-α) : ℝ) : ℂ) +
          ∑' k : ℕ, expOddShiftTerm m α s (k + 1) := by
      unfold expOddShiftSeries
      rw [hsum_sh.tsum_eq_zero_add, hk0_sh]
    have hlead1 : (((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) *
        (((Real.log 2) ^ m * (2 : ℝ) ^ (-α) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have hne : (Real.log 2) ^ m ≠ 0 := pow_ne_zero m hlg2_pos.ne'
      have h2cancel : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      have hr : ((2 : ℝ) ^ α / (Real.log 2) ^ m) * ((Real.log 2) ^ m * (2 : ℝ) ^ (-α)) = 1 := by
        calc ((2 : ℝ) ^ α / (Real.log 2) ^ m) * ((Real.log 2) ^ m * (2 : ℝ) ^ (-α))
            = ((2 : ℝ) ^ α / (Real.log 2) ^ m * (Real.log 2) ^ m) * (2 : ℝ) ^ (-α) := by ring
          _ = (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) := by rw [div_mul_cancel₀ _ hne]
          _ = 1 := h2cancel
      exact_mod_cast hr
    rw [hsplit, mul_add, hlead1, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hts := norm_tsum_le_tsum_norm
      ((summable_nat_add_iff (f := fun k : ℕ => ‖expOddShiftTerm m α s k‖) 1).mpr hsum_sh.norm)
    calc ((2 : ℝ) ^ α / (Real.log 2) ^ m) * ‖∑' k : ℕ, expOddShiftTerm m α s (k + 1)‖
        ≤ ((2 : ℝ) ^ α / (Real.log 2) ^ m) *
            (3 * (3 : ℝ) ^ (-α) * (2 : ℝ) ^ σ₀ * α * ((m : ℝ) * I₁ + I₂)) :=
          mul_le_mul_of_nonneg_left (hts.trans htail_sh_le) (by positivity)
      _ = ((3 / (Real.log 2) ^ m) * ((2 : ℝ) ^ σ₀ * ((m : ℝ) * I₁ + I₂))) *
            (α * ((2 : ℝ) ^ α * (3 : ℝ) ^ (-α))) := by ring
      _ = ((3 / (Real.log 2) ^ m) * ((2 : ℝ) ^ σ₀ * ((m : ℝ) * I₁ + I₂))) *
            (α * ((2 : ℝ) / 3) ^ α) := by rw [h23_pow]
      _ ≤ C_all * (α * ((2 : ℝ) / 3) ^ α) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [C_all]
          have : 0 ≤ (3 / (Real.log 2) ^ m) * S_tr := by positivity
          linarith
      _ < ε := hsmall_rate
  have hre_sh : (1 - ε) * ((Real.log 2) ^ m * (2 : ℝ) ^ (-α)) < (expOddShiftSeries m α s).re := by
    have hre_abs := (Complex.abs_re_le_norm
      ((((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expOddShiftSeries m α s - 1)).trans_lt hsh_close
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re] at hre_abs
    have hgt : 1 - ε < ((2 : ℝ) ^ α / (Real.log 2) ^ m) * (expOddShiftSeries m α s).re := by
      linarith [(abs_lt.mp hre_abs).1]
    have hpos_fac : 0 < (Real.log 2) ^ m * (2 : ℝ) ^ (-α) := by positivity
    have hmul := mul_lt_mul_of_pos_right hgt hpos_fac
    have hcancel : ((2 : ℝ) ^ α / (Real.log 2) ^ m) * (expOddShiftSeries m α s).re *
        ((Real.log 2) ^ m * (2 : ℝ) ^ (-α)) = (expOddShiftSeries m α s).re := by
      have hne : (Real.log 2) ^ m ≠ 0 := pow_ne_zero m hlg2_pos.ne'
      have h2c : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      calc ((2 : ℝ) ^ α / (Real.log 2) ^ m) * (expOddShiftSeries m α s).re *
            ((Real.log 2) ^ m * (2 : ℝ) ^ (-α))
          = (((2 : ℝ) ^ α / (Real.log 2) ^ m) * (Real.log 2) ^ m) *
              (2 : ℝ) ^ (-α) * (expOddShiftSeries m α s).re := by ring
        _ = (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) * (expOddShiftSeries m α s).re := by
            rw [div_mul_cancel₀ _ hne]
        _ = (expOddShiftSeries m α s).re := by rw [h2c, one_mul]
    rwa [hcancel] at hmul
  -- 2. `expCoalescedTrace` localization:
  have hn0_tr : expCoalescedTraceTerm m α s 0 =
      (((Real.log 2) ^ m * (2 : ℝ) ^ (-α) : ℝ) : ℂ) * (1 - (2 : ℂ) ^ (-s)) := by
    unfold expCoalescedTraceTerm
    simp
  have htr_close :
      ‖(((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expCoalescedTrace m α s -
          (1 - (2 : ℂ) ^ (-s))‖ ≤ ε * ‖s‖ := by
    have hsplit : expCoalescedTrace m α s =
        (((Real.log 2) ^ m * (2 : ℝ) ^ (-α) : ℝ) : ℂ) * (1 - (2 : ℂ) ^ (-s)) +
          ∑' n : ℕ, expCoalescedTraceTerm m α s (n + 1) := by
      unfold expCoalescedTrace
      rw [hsum_tr.tsum_eq_zero_add, hn0_tr]
    have hlead1 : (((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) *
        ((((Real.log 2) ^ m * (2 : ℝ) ^ (-α) : ℝ) : ℂ) * (1 - (2 : ℂ) ^ (-s))) =
        1 - (2 : ℂ) ^ (-s) := by
      rw [← mul_assoc, ← Complex.ofReal_mul]
      have hne : (Real.log 2) ^ m ≠ 0 := pow_ne_zero m hlg2_pos.ne'
      have h2c : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      have hr : ((2 : ℝ) ^ α / (Real.log 2) ^ m) * ((Real.log 2) ^ m * (2 : ℝ) ^ (-α)) = 1 := by
        calc ((2 : ℝ) ^ α / (Real.log 2) ^ m) * ((Real.log 2) ^ m * (2 : ℝ) ^ (-α))
            = (((2 : ℝ) ^ α / (Real.log 2) ^ m) * (Real.log 2) ^ m) * (2 : ℝ) ^ (-α) := by ring
          _ = 1 := by rw [div_mul_cancel₀ _ hne, h2c]
      rw [show ((((2 : ℝ) ^ α / (Real.log 2) ^ m) *
        ((Real.log 2) ^ m * (2 : ℝ) ^ (-α)) : ℝ) : ℂ) = 1 by exact_mod_cast hr, one_mul]
    rw [hsplit, mul_add, hlead1, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hpt_tr : ∀ n : ℕ, ‖expCoalescedTraceTerm m α s (n + 1)‖ ≤
        (3 * (3 : ℝ) ^ (-α) * ‖s‖) *
          ((Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m *
            (((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ)) *
            (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1)))) := by
      intro n
      unfold expCoalescedTraceTerm
      have h1_ge1 : (1 : ℝ) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (n + 1) + 1)
      have h2_ge3 : (3 : ℝ) ≤ ((2 * (n + 1) + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ 2 * (n + 1) + 2)
      have h2_pos : (0 : ℝ) < ((2 * (n + 1) + 2 : ℕ) : ℝ) := by positivity
      have hlg_nn : 0 ≤ Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by linarith)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlg_nn m) (Real.rpow_nonneg h2_pos.le _))]
      have hpair := (RiemannGaussian.norm_pairedEtaCoreSummand_le hs0 (n + 1)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1_ge1 (by linarith)) (norm_nonneg s))
      have hrp_α : ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-α) ≤
          3 * (3 : ℝ) ^ (-α) * ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ) := by
        have hsplit_p : ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-α) =
            ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-(α - 1)) *
              ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add h2_pos]; congr 1; ring
        have hle3 : ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-(α - 1)) ≤ 3 * (3 : ℝ) ^ (-α) := by
          calc ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-(α - 1))
              ≤ (3 : ℝ) ^ (-(α - 1)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h2_ge3 (by linarith)
            _ = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-α) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
                congr 1; ring
            _ = 3 * (3 : ℝ) ^ (-α) := by rw [Real.rpow_one]
        rw [hsplit_p]
        exact mul_le_mul_of_nonneg_right hle3 (by positivity)
      calc ((Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m * ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-α)) *
              ‖(((2 * (n + 1) + 1 : ℕ) : ℝ) : ℂ) ^ (-s) -
                (((2 * (n + 1) + 2 : ℕ) : ℝ) : ℂ) ^ (-s)‖
          ≤ ((Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m *
              (3 * (3 : ℝ) ^ (-α) * ((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ))) *
              (‖s‖ * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp_α (pow_nonneg hlg_nn m))
              hpair (norm_nonneg _) (by positivity)
        _ = (3 * (3 : ℝ) ^ (-α) * ‖s‖) *
              ((Real.log ((2 * (n + 1) + 2 : ℕ) : ℝ)) ^ m *
                (((2 * (n + 1) + 2 : ℕ) : ℝ) ^ (-1 : ℝ)) *
                (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ (-(σ₀ + 1)))) := by ring
    have hsum_sh_tr :=
      (summable_nat_add_iff (f := fun n : ℕ => ‖expCoalescedTraceTerm m α s n‖) 1).mpr hsum_tr.norm
    have hts_tr := (norm_tsum_le_tsum_norm hsum_sh_tr).trans
      ((hsum_sh_tr.tsum_le_tsum hpt_tr (hsum_tr_tail.mul_left _)).trans_eq
        (tsum_mul_left))
    calc ((2 : ℝ) ^ α / (Real.log 2) ^ m) * ‖∑' n : ℕ, expCoalescedTraceTerm m α s (n + 1)‖
        ≤ ((2 : ℝ) ^ α / (Real.log 2) ^ m) * ((3 * (3 : ℝ) ^ (-α) * ‖s‖) * S_tr) :=
          mul_le_mul_of_nonneg_left hts_tr (by positivity)
      _ = (((3 / (Real.log 2) ^ m) * S_tr) * ((2 : ℝ) ^ α * (3 : ℝ) ^ (-α))) * ‖s‖ := by ring
      _ = (((3 / (Real.log 2) ^ m) * S_tr) * ((2 : ℝ) / 3) ^ α) * ‖s‖ := by rw [h23_pow]
      _ ≤ (C_all * (α * ((2 : ℝ) / 3) ^ α)) * ‖s‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg s)
          have h1 : ((2 : ℝ) / 3) ^ α ≤ α * ((2 : ℝ) / 3) ^ α :=
            le_mul_of_one_le_left (by positivity) hα1
          have h2 : (3 / (Real.log 2) ^ m) * S_tr ≤ C_all := by
            dsimp only [C_all]
            have : 0 ≤ (3 / (Real.log 2) ^ m) * ((2 : ℝ) ^ σ₀ * ((m : ℝ) * I₁ + I₂)) := by positivity
            linarith
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
            (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ ≤ ε * ‖s‖ := mul_le_mul_of_nonneg_right hsmall_rate.le (norm_nonneg s)
  -- 3. Shifted derivative concentration:
  have hjet_close :
      ‖(((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) *
          ((-1 : ℂ) ^ m * iteratedDeriv m RiemannGaussian.pairedEtaCore (s + (α : ℂ))) -
          (-(2 : ℂ) ^ (-s))‖ < ε * (1 + ‖s‖) := by
    have heq : (-1 : ℂ) ^ m * iteratedDeriv m RiemannGaussian.pairedEtaCore (s + (α : ℂ)) =
        expCoalescedTrace m α s - expOddShiftSeries m α s := by
      rw [hlaw]; ring
    rw [heq, mul_sub]
    have hid : (((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expCoalescedTrace m α s -
          (((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expOddShiftSeries m α s -
          (-(2 : ℂ) ^ (-s)) =
        ((((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expCoalescedTrace m α s -
          (1 - (2 : ℂ) ^ (-s))) -
        ((((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expOddShiftSeries m α s - 1) := by ring
    rw [hid]
    have htri := norm_sub_le
      ((((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expCoalescedTrace m α s -
        (1 - (2 : ℂ) ^ (-s)))
      ((((2 : ℝ) ^ α / (Real.log 2) ^ m : ℝ) : ℂ) * expOddShiftSeries m α s - 1)
    linarith
  exact ⟨hsh_close, hre_sh, htr_close, hjet_close⟩

/-! ### Part 3: Trans-Node Convexity and Exponential Saddle Divergence of Single-Node Polynomials -/

private lemma shiftedTaylorPoly_coalescedFilter_eq (m d : ℕ) (a : ℝ) :
    shiftedTaylorPoly (coalescedFilter m d a) = coalescedShiftedPoly m d a := by
  unfold shiftedTaylorPoly
  exact coalescedFilter_comp_sub_log_two m d a

private lemma coalescedShiftedPoly_eval_eq (m d : ℕ) (a u : ℝ) :
    (coalescedShiftedPoly m d a).eval u = u ^ m * (1 - a * u) ^ d := by
  simp [coalescedShiftedPoly]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-2 * x)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring,
    Real.exp_zero, mul_one] at h4
  exact h4

private lemma transNode_odd_increment_ge_half_double
    {α : ℝ} (hα : 0 < α) {d : ℕ} (hd6 : 6 ≤ d)
    {k : ℕ} (hk_lo : Real.exp ((d : ℝ) / α) ≤ ((2 * k : ℕ) : ℝ))
    (hk_hi : ((2 * k + 2 : ℕ) : ℝ) ≤ Real.exp ((d : ℝ) / α + (d : ℝ) - 1)) :
    (((α / (d : ℝ)) * Real.log ((2 * k + 2 : ℕ) : ℝ) - 1) ^ d -
      ((α / (d : ℝ)) * Real.log ((2 * k + 1 : ℕ) : ℝ) - 1) ^ d) ≥
    (1 / 2 : ℝ) *
      (((α / (d : ℝ)) * Real.log ((2 * k + 2 : ℕ) : ℝ) - 1) ^ d -
        ((α / (d : ℝ)) * Real.log ((2 * k : ℕ) : ℝ) - 1) ^ d) := by
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set A : ℝ := Real.exp ((d : ℝ) / α)
  set B : ℝ := Real.exp ((d : ℝ) / α + (d : ℝ) - 1)
  have hB_pos : 0 < B := Real.exp_pos _
  let w : ℝ → ℝ := fun x => (α / (d : ℝ)) * Real.log x - 1
  let g : ℝ → ℝ := fun x => (w x) ^ d
  let g' : ℝ → ℝ := fun x => (α / x) * (w x) ^ (d - 1)
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := by
    intro x hx
    have hw : HasDerivAt w ((α / (d : ℝ)) * x⁻¹) x := by
      dsimp only [w]
      simpa using ((Real.hasDerivAt_log hx.ne').const_mul (α / (d : ℝ))).sub_const 1
    have hd := hw.pow d
    refine hd.congr_deriv ?_
    dsimp only [g']
    have hdr_ne : (d : ℝ) ≠ 0 := hdr_pos.ne'
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp [hdr_ne, hx_ne]
  have hg'_cont_on : ContinuousOn g' (Icc A B) := by
    have hA_pos : 0 < A := Real.exp_pos _
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hx.1
    have hcont_at : ContinuousAt g' x := by
      dsimp only [g', w]
      exact (continuousAt_const.div continuousAt_id hx_pos.ne').mul
        (((continuousAt_const.mul (Real.continuousAt_log hx_pos.ne')).sub
          continuousAt_const).pow (d - 1))
    exact hcont_at.continuousWithinAt
  -- Show `g'` is `MonotoneOn (Icc A B)` via nonnegative derivative on `Ioo A B`:
  have hg'_mono : MonotoneOn g' (Icc A B) := by
    let g'' : ℝ → ℝ := fun x =>
      (α / x ^ 2) * (w x) ^ (d - 2) * ((α * ((d : ℝ) - 1) / (d : ℝ)) - w x)
    have hg'_diff : ∀ x ∈ Ioo A B, HasDerivAt g' (g'' x) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx.1
      have hd_inv : HasDerivAt (fun y : ℝ => α / y) (-(α / x ^ 2)) x := by
        simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv hx_pos.ne').const_mul α
      have hw : HasDerivAt w ((α / (d : ℝ)) * x⁻¹) x := by
        dsimp only [w]
        simpa using ((Real.hasDerivAt_log hx.ne').const_mul (α / (d : ℝ))).sub_const 1
      have hd_pow := hw.pow (d - 1)
      refine (hd_inv.mul hd_pow).congr_deriv ?_
      dsimp only [g'']
      have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hd2_eq : d - 1 - 1 = d - 2 := by omega
      have hpow_split : (w x) ^ (d - 1) = (w x) ^ (d - 2) * w x := by
        conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
      rw [hd2_eq, hd1_eq, hpow_split]
      have hdr_ne : (d : ℝ) ≠ 0 := hdr_pos.ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      field_simp [hdr_ne, hx_ne]
    refine monotoneOn_of_deriv_nonneg (convex_Icc A B) hg'_cont_on
      (fun x hx => (hg'_diff x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hg'_diff x hx).deriv]
    dsimp only [g'', w]
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx.1
    have hlg_lo : (d : ℝ) / α ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx.1.le
      rwa [Real.log_exp] at this
    have hlg_hi : Real.log x ≤ (d : ℝ) / α + (d : ℝ) - 1 := by
      have := Real.log_le_log hx_pos hx.2.le
      rwa [Real.log_exp] at this
    have hw_nn : 0 ≤ (α / (d : ℝ)) * Real.log x - 1 := by
      have hm := mul_le_mul_of_nonneg_left hlg_lo (div_nonneg hα.le hdr_pos.le)
      linarith [show (α / (d : ℝ)) * ((d : ℝ) / α) = 1 by field_simp [hdr_pos.ne', hα.ne']]
    have hw_hi : (α / (d : ℝ)) * Real.log x - 1 ≤ α * ((d : ℝ) - 1) / (d : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlg_hi (div_nonneg hα.le hdr_pos.le)
      have heq : (α / (d : ℝ)) * ((d : ℝ) / α + (d : ℝ) - 1) - 1 =
          α * ((d : ℝ) - 1) / (d : ℝ) := by
        field_simp [hdr_pos.ne', hα.ne']
      linarith
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hw_nn _)) (sub_nonneg.mpr hw_hi)
  set x₀ : ℝ := ((2 * k : ℕ) : ℝ)
  set x₁ : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  set x₂ : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have hx01 : x₀ ≤ x₁ := by dsimp only [x₀, x₁]; exact_mod_cast (by omega : 2 * k ≤ 2 * k + 1)
  have hx12 : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hsub1 : Set.uIcc x₀ x₁ ⊆ Icc A B := by
    rw [Set.uIcc_of_le hx01]; exact Icc_subset_Icc hk_lo (hx12.trans hk_hi)
  have hsub2 : Set.uIcc x₁ x₂ ⊆ Icc A B := by
    rw [Set.uIcc_of_le hx12]; exact Icc_subset_Icc (hk_lo.trans hx01) hk_hi
  have hftc1 : g x₁ - g x₀ = ∫ t in x₀..x₁, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg_deriv t (lt_of_lt_of_le (Real.exp_pos _) (hsub1 ht).1))
      ((hg'_cont_on.mono hsub1).intervalIntegrable)).symm
  have hftc2 : g x₂ - g x₁ = ∫ t in x₁..x₂, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg_deriv t (lt_of_lt_of_le (Real.exp_pos _) (hsub2 ht).1))
      ((hg'_cont_on.mono hsub2).intervalIntegrable)).symm
  have hint_le1 : (∫ t in x₀..x₁, g' t) ≤ g' x₁ := by
    have hlen : x₁ - x₀ = 1 := by dsimp only [x₀, x₁]; push_cast; ring
    calc (∫ t in x₀..x₁, g' t)
        ≤ ∫ _t in x₀..x₁, g' x₁ :=
          intervalIntegral.integral_mono_on (μ := volume) hx01
            ((hg'_cont_on.mono hsub1).intervalIntegrable) intervalIntegrable_const
            fun t ht => hg'_mono ⟨hk_lo.trans ht.1, (ht.2.trans hx12).trans hk_hi⟩
              ⟨hk_lo.trans hx01, hx12.trans hk_hi⟩ ht.2
      _ = g' x₁ := by rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
  have hint_ge2 : g' x₁ ≤ ∫ t in x₁..x₂, g' t := by
    have hlen : x₂ - x₁ = 1 := by dsimp only [x₁, x₂]; push_cast; ring
    calc g' x₁ = ∫ _t in x₁..x₂, g' x₁ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
      _ ≤ ∫ t in x₁..x₂, g' t :=
          intervalIntegral.integral_mono_on (μ := volume) hx12
            intervalIntegrable_const ((hg'_cont_on.mono hsub2).intervalIntegrable)
            fun t ht => hg'_mono ⟨hk_lo.trans hx01, hx12.trans hk_hi⟩
              ⟨(hk_lo.trans hx01).trans ht.1, ht.2.trans hk_hi⟩ ht.1
  change g x₂ - g x₁ ≥ (1 / 2 : ℝ) * (g x₂ - g x₀)
  linarith

/-- **Explicit exponential trans-node saddle lower bound for single-node coalesced polynomials:**
for every `m : ℕ`, `σ₀ > 0`, `α > 0`, and `d ≥ 7`, the single-node filter
`P_d = coalescedFilter m d (α / d)` satisfies
`∑'_{k=0}^∞ ‖oddPolyShiftTerm P_d σ₀ (k + 1)‖ ≥ (1 / 4) exp(σ₀ - 6) (d / α)^m (α exp(-σ₀ - σ₀ / α))^d`. -/
theorem singleNode_polynomial_tail_exponential_lower_bound
    (m : ℕ) {σ₀ α : ℝ} (hσ₀ : 0 < σ₀) (hα : 0 < α) {d : ℕ} (hd7 : 7 ≤ d) :
    (1 / 4 : ℝ) * Real.exp (σ₀ - 6) * ((d : ℝ) / α) ^ m *
        (α * Real.exp (-σ₀ - σ₀ / α)) ^ d ≤
      ∑' k : ℕ, ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) (k + 1)‖ := by
  have hd6 : 6 ≤ d := by omega
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set A : ℝ := Real.exp ((d : ℝ) / α)
  set B : ℝ := Real.exp ((d : ℝ) / α + (d : ℝ) - 1)
  have hB_pos : 0 < B := Real.exp_pos _
  have hA_gt1 : 1 < A := Real.one_lt_exp_iff.mpr (div_pos hdr_pos hα)
  have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he6_ge64 : (64 : ℝ) ≤ Real.exp ((d : ℝ) - 1) := by
    have h6 : (6 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd7
      linarith
    have hp6 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1_ge2 6
    rw [← Real.exp_nat_mul] at hp6
    have hexp_mono : Real.exp ((6 : ℕ) * 1) ≤ Real.exp ((d : ℝ) - 1) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have h26 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
    linarith
  have hB_eq : B = A * Real.exp ((d : ℝ) - 1) := by
    dsimp only [A, B]
    rw [show (d : ℝ) / α + (d : ℝ) - 1 = (d : ℝ) / α + ((d : ℝ) - 1) by ring, Real.exp_add]
  set k_lo : ℕ := Nat.ceil (A / 2)
  set k_hi : ℕ := Nat.floor ((B - 2) / 2)
  have hk_lo1 : 1 ≤ k_lo := Nat.ceil_pos.mpr (by positivity)
  have h2klo_ge : A ≤ ((2 * k_lo : ℕ) : ℝ) := by
    have hc : A / 2 ≤ (k_lo : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have h2klo_le : ((2 * k_lo : ℕ) : ℝ) ≤ A * Real.exp 2 := by
    have hc : (k_lo : ℝ) < A / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have hp2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1_ge2 2
      rw [← Real.exp_nat_mul] at hp2
      have : Real.exp ((2 : ℕ) * 1) = Real.exp 2 := by congr 1; norm_num
      linarith
    have h4A : 4 * A ≤ A * Real.exp 2 := mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le |> fun h => by
      simpa only [mul_comm (4 : ℝ) A] using mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
    push_cast; linarith
  have h64A_le_B : 64 * A ≤ B := by
    rw [hB_eq, mul_comm (64 : ℝ) A]
    exact mul_le_mul_of_nonneg_left he6_ge64 (Real.exp_pos _).le
  have hk_le_hi : k_lo ≤ k_hi := by
    refine Nat.le_floor ?_
    have hc : (k_lo : ℝ) < A / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h2khi_hi : ((2 * k_hi + 2 : ℕ) : ℝ) ≤ B := by
    have hf : (k_hi : ℝ) ≤ (B - 2) / 2 := Nat.floor_le (by linarith)
    push_cast; linarith
  have h2khi_lo : Real.exp ((d : ℝ) / α + (d : ℝ) - 3) ≤ ((2 * k_hi + 2 : ℕ) : ℝ) := by
    have hf : (B - 2) / 2 - 1 < (k_hi : ℝ) := Nat.sub_one_lt_floor _
    have hB_half : B / 2 ≤ ((2 * k_hi + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    have he_m2 : Real.exp ((d : ℝ) / α + (d : ℝ) - 3) ≤ B / 2 := by
      dsimp only [B]
      have hrew : (d : ℝ) / α + (d : ℝ) - 1 = ((d : ℝ) / α + (d : ℝ) - 3) + 2 := by ring
      rw [hrew, Real.exp_add]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have hp2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1_ge2 2
        rw [← Real.exp_nat_mul] at hp2
        have : Real.exp ((2 : ℕ) * 1) = Real.exp 2 := by congr 1; norm_num
        linarith
      have hm4 := mul_le_mul_of_nonneg_left he2 (Real.exp_pos ((d : ℝ) / α + (d : ℝ) - 3)).le
      linarith
    exact he_m2.trans hB_half
  have hsum_P : Summable (fun k : ℕ =>
      ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) (k + 1)‖) := by
    have h1 := (adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift
      (coalescedFilter m d (α / d)) le_rfl ⟨(σ₀ : ℂ), by simp [hσ₀]⟩).1
    exact (summable_nat_add_iff
      (f := fun k : ℕ => ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) k‖) 1).mpr h1.norm
  -- Restrict infinite sum to `k - 1 ∈ Icc (k_lo - 1) (k_hi - 1)`:
  have hsub_sum :
      (∑ k ∈ Finset.Icc k_lo k_hi,
        ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) k‖) ≤
      ∑' j : ℕ, ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) (j + 1)‖ := by
    have hbij : (∑ k ∈ Finset.Icc k_lo k_hi,
        ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) k‖) =
        ∑ j ∈ Finset.Icc (k_lo - 1) (k_hi - 1),
          ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) (j + 1)‖ := by
      refine Finset.sum_nbij' (fun k => k - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro j _; omega
      · intro k hk; have := (Finset.mem_Icc.mp hk).1
        congr 2; omega
    rw [hbij]
    exact hsum_P.sum_le_tsum _ fun _ _ => norm_nonneg _
  refine le_trans ?_ hsub_sum
  let g : ℝ → ℝ := fun x => ((α / (d : ℝ)) * Real.log x - 1) ^ d
  have hterm_ge : ∀ k ∈ Finset.Icc k_lo k_hi,
      (1 / 2 : ℝ) * ((d : ℝ) / α) ^ m * B ^ (-σ₀) *
          (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k : ℕ) : ℝ)) ≤
        ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) k‖ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk_A : A ≤ ((2 * k : ℕ) : ℝ) :=
      h2klo_ge.trans (by exact_mod_cast (by omega : 2 * k_lo ≤ 2 * k))
    have hk_B : ((2 * k + 2 : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * k_hi + 2)).trans h2khi_hi
    have h2k1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    unfold oddPolyShiftTerm
    rw [← shiftedTaylorPoly_eval, ← shiftedTaylorPoly_eval,
      shiftedTaylorPoly_coalescedFilter_eq, coalescedShiftedPoly_eval_eq,
      coalescedShiftedPoly_eval_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos h2k1_pos, Complex.neg_re, Complex.ofReal_re]
    set u₁ : ℝ := Real.log ((2 * k + 1 : ℕ) : ℝ)
    set u₂ : ℝ := Real.log ((2 * k + 2 : ℕ) : ℝ)
    have hu1_ge : (d : ℝ) / α ≤ u₁ := by
      have hle : A ≤ ((2 * k + 1 : ℕ) : ℝ) :=
        hk_A.trans (by exact_mod_cast (by omega : 2 * k ≤ 2 * k + 1))
      have hlg := Real.log_le_log (Real.exp_pos _) hle
      rwa [Real.log_exp] at hlg
    have hu12 : u₁ ≤ u₂ := Real.log_le_log h2k1_pos
      (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))
    have hw1_nn : 0 ≤ (α / (d : ℝ)) * u₁ - 1 := by
      have hm := mul_le_mul_of_nonneg_left hu1_ge (div_nonneg hα.le hdr_pos.le)
      linarith [show (α / (d : ℝ)) * ((d : ℝ) / α) = 1 by field_simp [hdr_pos.ne', hα.ne']]
    have hw12 : (α / (d : ℝ)) * u₁ - 1 ≤ (α / (d : ℝ)) * u₂ - 1 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hu12 (div_nonneg hα.le hdr_pos.le)) 1
    have habs_diff : |u₂ ^ m * (1 - (α / (d : ℝ)) * u₂) ^ d -
        u₁ ^ m * (1 - (α / (d : ℝ)) * u₁) ^ d| ≥
        ((d : ℝ) / α) ^ m * (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k + 1 : ℕ) : ℝ)) := by
      have hsign : ∀ u : ℝ, (1 - (α / (d : ℝ)) * u) ^ d =
          (-1 : ℝ) ^ d * ((α / (d : ℝ)) * u - 1) ^ d := fun u => by
        rw [← mul_pow]; congr 1; ring
      rw [hsign u₂, hsign u₁]
      have hfactor : u₂ ^ m * ((-1 : ℝ) ^ d * ((α / (d : ℝ)) * u₂ - 1) ^ d) -
          u₁ ^ m * ((-1 : ℝ) ^ d * ((α / (d : ℝ)) * u₁ - 1) ^ d) =
          (-1 : ℝ) ^ d * (u₂ ^ m * g ((2 * k + 2 : ℕ) : ℝ) -
            u₁ ^ m * g ((2 * k + 1 : ℕ) : ℝ)) := by
        dsimp only [g, u₁, u₂]; ring
      rw [hfactor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hu_pow_ge : ((d : ℝ) / α) ^ m ≤ u₁ ^ m :=
        pow_le_pow_left₀ (div_nonneg hdr_pos.le hα.le) hu1_ge m
      have hu12_pow : u₁ ^ m ≤ u₂ ^ m :=
        pow_le_pow_left₀ (le_trans (div_nonneg hdr_pos.le hα.le) hu1_ge) hu12 m
      have hg12 : g ((2 * k + 1 : ℕ) : ℝ) ≤ g ((2 * k + 2 : ℕ) : ℝ) :=
        pow_le_pow_left₀ hw1_nn hw12 d
      have hg2_nn : 0 ≤ g ((2 * k + 2 : ℕ) : ℝ) :=
        pow_nonneg (hw1_nn.trans hw12) d
      have hsub_nn : 0 ≤ u₂ ^ m * g ((2 * k + 2 : ℕ) : ℝ) -
          u₁ ^ m * g ((2 * k + 1 : ℕ) : ℝ) := by
        have := mul_le_mul hu12_pow hg12 (pow_nonneg hw1_nn d)
          (pow_nonneg (le_trans (div_nonneg hdr_pos.le hα.le) (hu1_ge.trans hu12)) m)
        linarith
      rw [abs_of_nonneg hsub_nn]
      have h1 : u₁ ^ m * (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k + 1 : ℕ) : ℝ)) ≤
          u₂ ^ m * g ((2 * k + 2 : ℕ) : ℝ) - u₁ ^ m * g ((2 * k + 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hu12_pow hg2_nn
        linarith
      have h2 : ((d : ℝ) / α) ^ m * (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k + 1 : ℕ) : ℝ)) ≤
          u₁ ^ m * (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hu_pow_ge (sub_nonneg.mpr hg12)
      exact h2.trans h1
    have hconv := transNode_odd_increment_ge_half_double hα hd6 hk_A hk_B
    have hrp_B : B ^ (-σ₀) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_nonpos h2k1_pos
        ((by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)).trans hk_B) (by linarith)
    have hstep_g : (1 / 2 : ℝ) * ((d : ℝ) / α) ^ m *
        (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k : ℕ) : ℝ)) ≤
        |u₂ ^ m * (1 - (α / (d : ℝ)) * u₂) ^ d -
          u₁ ^ m * (1 - (α / (d : ℝ)) * u₁) ^ d| := by
      have hm := mul_le_mul_of_nonneg_left hconv (pow_nonneg (div_nonneg hdr_pos.le hα.le) m)
      linarith
    calc (1 / 2 : ℝ) * ((d : ℝ) / α) ^ m * B ^ (-σ₀) *
            (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k : ℕ) : ℝ))
        = ((1 / 2 : ℝ) * ((d : ℝ) / α) ^ m *
            (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k : ℕ) : ℝ))) * B ^ (-σ₀) := by ring
      _ ≤ |u₂ ^ m * (1 - (α / (d : ℝ)) * u₂) ^ d -
            u₁ ^ m * (1 - (α / (d : ℝ)) * u₁) ^ d| * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ₀) :=
          mul_le_mul hstep_g hrp_B (Real.rpow_nonneg hB_pos.le _) (abs_nonneg _)
  -- Telescope `∑_{k = k_lo}^{k_hi} (g(2k + 2) - g(2k))`:
  have htele : (∑ k ∈ Finset.Icc k_lo k_hi,
      (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k : ℕ) : ℝ))) =
      g ((2 * k_hi + 2 : ℕ) : ℝ) - g ((2 * k_lo : ℕ) : ℝ) := by
    have hbij : (∑ k ∈ Finset.Icc k_lo k_hi,
        (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range (k_hi + 1 - k_lo),
          (g ((2 * (k_lo + (j + 1)) : ℕ) : ℝ) - g ((2 * (k_lo + j) : ℕ) : ℝ)) := by
      refine Finset.sum_nbij' (fun k => k - k_lo) (fun j => k_lo + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro j hj; have := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro j _; omega
      · intro k hk; have := (Finset.mem_Icc.mp hk).1
        congr 2 <;> congr 1 <;> omega
    rw [hbij, Finset.sum_range_sub (fun j => g ((2 * (k_lo + j) : ℕ) : ℝ))]
    congr 2 <;> congr 1 <;> omega
  -- Lower-bound `g(2 k_hi + 2) - g(2 k_lo)`:
  have hg_diff_ge : (1 / 2 : ℝ) * Real.exp (-6) * α ^ d ≤
      g ((2 * k_hi + 2 : ℕ) : ℝ) - g ((2 * k_lo : ℕ) : ℝ) := by
    have hlg_hi : (d : ℝ) / α + (d : ℝ) - 3 ≤ Real.log ((2 * k_hi + 2 : ℕ) : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h2khi_lo
      rwa [Real.log_exp] at this
    have hw_hi : α * (1 - 3 / (d : ℝ)) ≤ (α / (d : ℝ)) * Real.log ((2 * k_hi + 2 : ℕ) : ℝ) - 1 := by
      have hm := mul_le_mul_of_nonneg_left hlg_hi (div_nonneg hα.le hdr_pos.le)
      have hid : (α / (d : ℝ)) * ((d : ℝ) / α + (d : ℝ) - 3) - 1 = α * (1 - 3 / (d : ℝ)) := by
        field_simp [hdr_pos.ne', hα.ne']
      linarith
    have hlg_lo : Real.log ((2 * k_lo : ℕ) : ℝ) ≤ (d : ℝ) / α + 2 := by
      have hpos : (0 : ℝ) < ((2 * k_lo : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h2klo_ge
      have hlg := Real.log_le_log hpos h2klo_le
      dsimp only [A] at hlg
      rwa [← Real.exp_add, Real.log_exp] at hlg
    have hw_lo_nn : 0 ≤ (α / (d : ℝ)) * Real.log ((2 * k_lo : ℕ) : ℝ) - 1 := by
      have hlg0 : (d : ℝ) / α ≤ Real.log ((2 * k_lo : ℕ) : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) h2klo_ge; rwa [Real.log_exp] at this
      have hm := mul_le_mul_of_nonneg_left hlg0 (div_nonneg hα.le hdr_pos.le)
      linarith [show (α / (d : ℝ)) * ((d : ℝ) / α) = 1 by field_simp [hdr_pos.ne', hα.ne']]
    have hw_lo_le : (α / (d : ℝ)) * Real.log ((2 * k_lo : ℕ) : ℝ) - 1 ≤
        (1 / 2 : ℝ) * ((α / (d : ℝ)) * Real.log ((2 * k_hi + 2 : ℕ) : ℝ) - 1) := by
      have hm := mul_le_mul_of_nonneg_left hlg_lo (div_nonneg hα.le hdr_pos.le)
      have hid : (α / (d : ℝ)) * ((d : ℝ) / α + 2) - 1 = 2 * α / (d : ℝ) := by
        field_simp [hdr_pos.ne', hα.ne']
      have hd7r : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd7
      have h2_le_half : 2 * α / (d : ℝ) ≤ (1 / 2 : ℝ) * (α * (1 - 3 / (d : ℝ))) := by
        rw [show (1 / 2 : ℝ) * (α * (1 - 3 / (d : ℝ))) = (α * ((d : ℝ) - 3)) / (2 * (d : ℝ)) by
          field_simp [hdr_pos.ne']]
        rw [div_le_div_iff₀ hdr_pos (by positivity)]
        have h7mul : α * 7 ≤ α * (d : ℝ) := mul_le_mul_of_nonneg_left hd7r hα.le
        have hdmul : 0 ≤ (d : ℝ) * (α * ((d : ℝ) - 7)) :=
          mul_nonneg hdr_pos.le (mul_nonneg hα.le (by linarith))
        linarith
      linarith
    have hg_lo_half : g ((2 * k_lo : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * g ((2 * k_hi + 2 : ℕ) : ℝ) := by
      dsimp only [g]
      calc ((α / (d : ℝ)) * Real.log ((2 * k_lo : ℕ) : ℝ) - 1) ^ d
          ≤ ((1 / 2 : ℝ) * ((α / (d : ℝ)) * Real.log ((2 * k_hi + 2 : ℕ) : ℝ) - 1)) ^ d :=
            pow_le_pow_left₀ hw_lo_nn hw_lo_le d
        _ = (1 / 2 : ℝ) ^ d * g ((2 * k_hi + 2 : ℕ) : ℝ) := mul_pow _ _ _
        _ ≤ (1 / 2 : ℝ) * g ((2 * k_hi + 2 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_
              (pow_nonneg (le_trans hw_lo_nn (by linarith [hw_lo_le])) d)
            calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ = 1 / 2 := pow_one _
    have hg_hi_ge : Real.exp (-6) * α ^ d ≤ g ((2 * k_hi + 2 : ℕ) : ℝ) := by
      dsimp only [g]
      have h3d_le : 3 / (d : ℝ) ≤ 1 / 2 := by
        have hd6r : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
        rw [div_le_div_iff₀ hdr_pos two_pos]; linarith
      have hexp_1m : Real.exp (-2 * (3 / (d : ℝ))) ≤ 1 - 3 / (d : ℝ) :=
        exp_neg_two_mul_le_one_sub (by positivity) h3d_le
      calc Real.exp (-6) * α ^ d
          = α ^ d * (Real.exp (-2 * (3 / (d : ℝ)))) ^ d := by
            rw [← Real.exp_nat_mul, mul_comm (α ^ d)]
            congr 2; field_simp [hdr_pos.ne']
        _ ≤ α ^ d * (1 - 3 / (d : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hexp_1m d)
              (by positivity)
        _ = (α * (1 - 3 / (d : ℝ))) ^ d := (mul_pow _ _ _).symm
        _ ≤ ((α / (d : ℝ)) * Real.log ((2 * k_hi + 2 : ℕ) : ℝ) - 1) ^ d :=
            pow_le_pow_left₀ (mul_nonneg hα.le (by linarith)) hw_hi d
    linarith
  have hB_rpow : B ^ (-σ₀) = Real.exp (σ₀) * (Real.exp (-σ₀ - σ₀ / α)) ^ d := by
    dsimp only [B]
    rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; field_simp [hα.ne']
  calc (1 / 4 : ℝ) * Real.exp (σ₀ - 6) * ((d : ℝ) / α) ^ m *
          (α * Real.exp (-σ₀ - σ₀ / α)) ^ d
      = (1 / 2 : ℝ) * ((d : ℝ) / α) ^ m * B ^ (-σ₀) *
          ((1 / 2 : ℝ) * Real.exp (-6) * α ^ d) := by
        rw [hB_rpow, mul_pow, show σ₀ - 6 = σ₀ + -6 by ring, Real.exp_add]
        ring
    _ ≤ (1 / 2 : ℝ) * ((d : ℝ) / α) ^ m * B ^ (-σ₀) *
          (g ((2 * k_hi + 2 : ℕ) : ℝ) - g ((2 * k_lo : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hg_diff_ge (by positivity)
    _ = ∑ k ∈ Finset.Icc k_lo k_hi,
          ((1 / 2 : ℝ) * ((d : ℝ) / α) ^ m * B ^ (-σ₀) *
            (g ((2 * k + 2 : ℕ) : ℝ) - g ((2 * k : ℕ) : ℝ))) := by
        rw [← htele, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc k_lo k_hi,
          ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) k‖ :=
        Finset.sum_le_sum hterm_ge

/-- **Exponential Saddle Divergence of High-Damping Single-Node Polynomial Filters:**
whenever `1 < α * exp (-σ₀ - σ₀ / α)` (`σ₀ > 0`, `m ≥ 1`), the tail-to-lead ratio of
`P_d = coalescedFilter m d (α / d)` at `s = σ₀` diverges to `+∞` as `d → ∞`. -/
theorem tendsto_singleNode_polynomial_tail_ratio_atTop
    {m : ℕ} (hm1 : 1 ≤ m) {σ₀ α : ℝ} (hσ₀ : 0 < σ₀)
    (hcrit : 1 < α * Real.exp (-σ₀ - σ₀ / α)) :
    Tendsto
      (fun d : ℕ =>
        (∑' k : ℕ, ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) (k + 1)‖) /
          ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) 0‖)
      atTop atTop := by
  have hα : 0 < α := by
    by_contra hle; push Not at hle
    have : α * Real.exp (-σ₀ - σ₀ / α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
    linarith
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c_base : ℝ := ((1 / 4 : ℝ) * Real.exp (σ₀ - 6) / (Real.log 2) ^ m)
  have hc_pos : 0 < c_base := by dsimp only [c_base]; positivity
  have hpow_top : Tendsto (fun d : ℕ => c_base * (α * Real.exp (-σ₀ - σ₀ / α)) ^ d)
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hcrit)
  refine Filter.tendsto_atTop_mono' atTop ?_ hpow_top
  filter_upwards [eventually_ge_atTop (max 7 (Nat.ceil α + 1))] with d hd
  have hd7 : 7 ≤ d := (le_max_left _ _).trans hd
  have hd_gt_α : α < (d : ℝ) := by
    have h1 : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
    have h2 : (Nat.ceil α : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (le_max_right 7 _).trans hd
    linarith
  have hd_gt_lg2 : α * Real.log 2 < (d : ℝ) := by
    have hlg2_le1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_iff_le_exp zero_lt_two).mpr this
    exact (mul_le_of_le_one_right hα.le hlg2_le1).trans_lt hd_gt_α
  have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlead_pos_le :
      0 < ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) 0‖ ∧
        ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) 0‖ ≤ (Real.log 2) ^ m := by
    unfold oddPolyShiftTerm
    rw [← shiftedTaylorPoly_eval, ← shiftedTaylorPoly_eval,
      shiftedTaylorPoly_coalescedFilter_eq, coalescedShiftedPoly_eval_eq,
      coalescedShiftedPoly_eval_eq]
    simp only [Nat.zero_add, Nat.cast_one, Real.log_one,
      zero_pow (by omega : m ≠ 0), zero_mul, sub_zero, Complex.ofReal_one,
      Complex.one_cpow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1m_pos : 0 < 1 - (α / (d : ℝ)) * Real.log 2 := by
      rw [div_mul_eq_mul_div, sub_pos, div_lt_one hdr_pos]; exact hd_gt_lg2
    have h1m_le1 : 1 - (α / (d : ℝ)) * Real.log 2 ≤ 1 := by
      have : 0 ≤ (α / (d : ℝ)) * Real.log 2 := by positivity
      linarith
    rw [show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num,
      abs_of_pos (mul_pos (pow_pos hlg2_pos m) (pow_pos h1m_pos d))]
    refine ⟨mul_pos (pow_pos hlg2_pos m) (pow_pos h1m_pos d), ?_⟩
    exact mul_le_of_le_one_right (pow_nonneg hlg2_pos.le m)
      (pow_le_one₀ h1m_pos.le h1m_le1)
  have hda_ge1 : 1 ≤ ((d : ℝ) / α) ^ m :=
    one_le_pow₀ ((one_le_div hα).mpr hd_gt_α.le)
  have htail := singleNode_polynomial_tail_exponential_lower_bound m hσ₀ hα hd7
  have htail' : (1 / 4 : ℝ) * Real.exp (σ₀ - 6) * (α * Real.exp (-σ₀ - σ₀ / α)) ^ d ≤
      ∑' k : ℕ, ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) (k + 1)‖ := by
    refine le_trans ?_ htail
    have h1 := mul_le_mul_of_nonneg_left hda_ge1 (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.exp (σ₀ - 6))
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc c_base * (α * Real.exp (-σ₀ - σ₀ / α)) ^ d
      = ((1 / 4 : ℝ) * Real.exp (σ₀ - 6) * (α * Real.exp (-σ₀ - σ₀ / α)) ^ d) / (Real.log 2) ^ m := by
        dsimp only [c_base]; ring
    _ ≤ (∑' k : ℕ, ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) (k + 1)‖) /
          ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) (σ₀ : ℂ) 0‖ :=
        div_le_div₀ (by positivity) htail' hlead_pos_le.1 hlead_pos_le.2

/-- **Critical-Line (`σ₀ = 1 / 2`) Single-Node Saddle Divergence for All `α ≥ 3`:**
on the critical line `s = 1 / 2`, every single-node polynomial family
`P_d = coalescedFilter m d (α / d)` (`m ≥ 1`, `α ≥ 3`) has tail-to-lead ratio `→ +∞` as `d → ∞`. -/
theorem criticalLine_singleNode_tail_ratio_atTop_of_ge_three
    {m : ℕ} (hm1 : 1 ≤ m) {α : ℝ} (hα3 : 3 ≤ α) :
    Tendsto
      (fun d : ℕ =>
        (∑' k : ℕ, ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) ((1 / 2 : ℝ) : ℂ) (k + 1)‖) /
          ‖oddPolyShiftTerm (coalescedFilter m d (α / d)) ((1 / 2 : ℝ) : ℂ) 0‖)
      atTop atTop := by
  refine tendsto_singleNode_polynomial_tail_ratio_atTop hm1 (by norm_num : (0 : ℝ) < 1 / 2) ?_
  have he1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_le1 : 1 / 2 + (1 / 2 : ℝ) / α ≤ 1 := by
    have : (1 / 2 : ℝ) / α ≤ 1 / 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hexp_lt3 : Real.exp (1 / 2 + (1 / 2 : ℝ) / α) < 3 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hexp_le1) he1_lt3
  have hm : Real.exp (1 / 2 + (1 / 2 : ℝ) / α) * Real.exp (-(1 / 2 : ℝ) - (1 / 2 : ℝ) / α) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hgt := mul_lt_mul_of_pos_right (lt_of_lt_of_le hexp_lt3 hα3)
    (Real.exp_pos (-(1 / 2 : ℝ) - (1 / 2 : ℝ) / α))
  rwa [hm] at hgt

#print axioms expCoalescedTrace_eq_shifted_iteratedDeriv_add_shift
#print axioms exists_highDamping_expCoalesced_concentration_every_multiplicity
#print axioms singleNode_polynomial_tail_exponential_lower_bound
#print axioms tendsto_singleNode_polynomial_tail_ratio_atTop
#print axioms criticalLine_singleNode_tail_ratio_atTop_of_ge_three

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet
