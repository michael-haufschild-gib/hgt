import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DegreeDCoherentTraceJetAndSub69993Propagation
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter.Resolution
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CompositionRigidity
import GaloisForLFunctions.HTGeometry.LocalExponentialTestClosure

/-!
# All-Multiplicity Coalesced Eta-Jet Positivity, Unconditional Higher-Jet Shell-2 Recovery, and Jet-Annihilated Route TTB Equivalence

This module breaks the single-node Stirling multiplicity cap (`m ≤ 3` at `Re s = 1 / 2`) and
removes the conditional `(trace P s).re ≤ 0` hypothesis from Route TTB coalesced-filter theory:

1. **Height-uniform all-multiplicity odd-harmonic concentration and simultaneous shell-2 trace
   localization (`exists_allMultiplicity_coalesced_filter_concentrated`)**:
   for **every** abscissa `σ₀ > 0`, **every** jet annihilation order `m : ℕ`, and **every**
   tolerance `ε > 0`, polynomial antiderivatives `Q(u) = ∫₀^u t^m R(t) dt` of `L²(e^{-(σ₀/2) t} dt)`
   approximants to a balanced two-step pulse on `(0, log 2] ∪ (log 2, log 3]` produce a real
   polynomial `P ∈ ℝ[X]` vanishing to order `≥ m + 1` at `-log 2` (`(shiftedTaylorPoly P).coeff j = 0`
   for all `0 ≤ j ≤ m`, annihilating `η₂(s), η₂'(s), ..., η₂^{(m)}(s)` identically) with `P(0) = 1`
   such that across **all** `s ∈ ℂ` with `σ₀ ≤ Re s` and arbitrary `Im s ∈ ℝ`:
   - `∑'_{k=0}^∞ ‖oddPolyShiftTerm P s (k + 1)‖ < ε` and `‖oddPolyShiftSeries P s - 1‖ < ε`
     (`1 - ε < Re (oddPolyShiftSeries P s)` height-uniformly),
   - `‖AdjacentEnergyFilter.trace P s - (1 - 2^{-s})‖ ≤ ε ‖s‖`, and
   - the purely higher-order (`j ≥ m + 1`) Taylor–eta jet functional `higherEtaJetFunctional m P s`
     satisfies `‖higherEtaJetFunctional m P s - (-2^{-s})‖ < ε (1 + ‖s‖)` unconditionally.

2. **Unconditional infinite higher-jet support (`exists_higher_iteratedDeriv_pairedEtaCore_ne_zero`)**:
   for **every** `s ∈ ℂ` with `0 < Re s` (including every nontrivial zeta zero of arbitrary
   multiplicity) and **every** `m : ℕ`, there exists `j > m` with `η₂^{(j)}(s) ≠ 0`.

3. **Universal jet-annihilated shell-2 mass recovery and `RiemannHypothesis` equivalence
   (`exists_universal_jetAnnihilated_shell2_recovery_and_rh_criterion`)**:
   for **every** prescribed annihilation order `m : ℕ`, one `s`-independent polynomial sequence
   `P : ℕ → ℝ[X]` annihilating `η₂, η₂', ..., η₂^{(m)}` identically satisfies
   `higherEtaJetFunctional m (P k) s → -2^{-s}` and
   `2 ‖higherEtaJetFunctional m (P k) s‖² → 2^{1 - 2 Re s} = shellMass s 2` across all `Re s > 0`,
   characterizing `RiemannHypothesis` by `2 ‖higherEtaJetFunctional m (P k) ρ‖² → 1` at every
   open-strip zero `ζ(ρ) = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet

open Complex Filter Set MeasureTheory Finset
open scoped Topology BigOperators NNReal ENNReal
open OccupationRefinement.NormalizedTrace

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Order-`(m + 1)` Polynomial Antiderivative and Continuum Tail Bounds -/

/-- Order-`(m + 1)` polynomial antiderivative `Q_{m, R}(X) = ∑_{i=0}^{deg R} (r_i / (m + i + 1)) X^{m + i + 1}`
satisfying `Q_{m, R}(0) = 0` and `Q_{m, R}'(t) = t^m R(t)`. -/
def polyAntideriv (m : ℕ) (R : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff i / ((m + i + 1 : ℕ) : ℝ)) * Polynomial.X ^ (m + i + 1)

theorem polyAntideriv_coeff_eq_zero {m : ℕ} (R : Polynomial ℝ) {j : ℕ} (hj : j ≤ m) :
    (polyAntideriv m R).coeff j = 0 := by
  unfold polyAntideriv
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

theorem polyAntideriv_eval_zero (m : ℕ) (R : Polynomial ℝ) :
    (polyAntideriv m R).eval 0 = 0 := by
  unfold polyAntideriv
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [zero_pow (by omega : m + i + 1 ≠ 0)]

theorem hasDerivAt_polyAntideriv (m : ℕ) (R : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (polyAntideriv m R).eval x) (t ^ m * R.eval t) t := by
  have heval : (fun x : ℝ => (polyAntideriv m R).eval x) =
      fun x : ℝ => ∑ i ∈ Finset.range (R.natDegree + 1),
        (R.coeff i / ((m + i + 1 : ℕ) : ℝ)) * x ^ (m + i + 1) := by
    ext x
    unfold polyAntideriv
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [heval]
  have hsum : ∀ n : ℕ, HasDerivAt
      (fun x : ℝ => ∑ i ∈ Finset.range n,
        (R.coeff i / ((m + i + 1 : ℕ) : ℝ)) * x ^ (m + i + 1))
      (∑ i ∈ Finset.range n, t ^ m * (R.coeff i * t ^ i)) t := by
    intro n
    induction n with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using hasDerivAt_const t (0 : ℝ)
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      refine ih.add ?_
      have hne : ((m + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd := ((hasDerivAt_id' t).pow (m + k + 1)).const_mul
        (R.coeff k / ((m + k + 1 : ℕ) : ℝ))
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      rw [pow_add]
      field_simp [hne]
  refine (hsum (R.natDegree + 1)).congr_deriv ?_
  rw [← Finset.mul_sum, Polynomial.eval_eq_sum_range]

theorem polyAntideriv_sub_eq_integral (m : ℕ) (R : Polynomial ℝ) (a b : ℝ) :
    (polyAntideriv m R).eval b - (polyAntideriv m R).eval a =
      ∫ t in a..b, t ^ m * R.eval t := by
  have hcont : Continuous (fun t : ℝ => t ^ m * R.eval t) :=
    (continuous_pow m).mul R.continuous
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_polyAntideriv m R t) (hcont.intervalIntegrable a b)).symm

/-- Shifted filter `P_{m, R}(X) = Q_{m, R}(X + log 2)`, whose `shiftedTaylorPoly` is `polyAntideriv m R`. -/
def coalescedAntiderivFilter (m : ℕ) (R : Polynomial ℝ) : Polynomial ℝ :=
  (polyAntideriv m R).comp (Polynomial.X + Polynomial.C (Real.log 2))

theorem shiftedTaylorPoly_coalescedAntiderivFilter (m : ℕ) (R : Polynomial ℝ) :
    shiftedTaylorPoly (coalescedAntiderivFilter m R) = polyAntideriv m R := by
  unfold shiftedTaylorPoly coalescedAntiderivFilter
  have hid : (Polynomial.X + Polynomial.C (Real.log 2)).comp
      (Polynomial.X - Polynomial.C (Real.log 2)) = (Polynomial.X : Polynomial ℝ) := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel]
  rw [Polynomial.comp_assoc, hid, Polynomial.comp_X]

theorem coalescedAntiderivFilter_eval_zero (m : ℕ) (R : Polynomial ℝ) :
    (coalescedAntiderivFilter m R).eval 0 = (polyAntideriv m R).eval (Real.log 2) := by
  simp [coalescedAntiderivFilter]

/-- Purely higher-order (`j ≥ m + 1`) Taylor–eta jet functional
`∑_{j = m + 1}^{deg P} (-1)^j · (shiftedTaylorPoly P).coeff j · η₂^{(j)}(s)`. -/
def higherEtaJetFunctional (m : ℕ) (P : Polynomial ℝ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (m + 1) P.natDegree,
    ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) *
      iteratedDeriv j RiemannGaussian.pairedEtaCore s

theorem higherEtaJetFunctional_eq_trace_sub_shift
    {m : ℕ} {P : Polynomial ℝ} (hvanish : ∀ j ≤ m, (shiftedTaylorPoly P).coeff j = 0)
    (s : AdjacentEnergyFilter.Positive) :
    higherEtaJetFunctional m P s.val =
      AdjacentEnergyFilter.trace P s - oddPolyShiftSeries P s.val := by
  have htr := (adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift P le_rfl s).2
  have hjet_eq :
      (∑ j ∈ Finset.range (P.natDegree + 1),
        ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) *
          iteratedDeriv j RiemannGaussian.pairedEtaCore s.val) =
      higherEtaJetFunctional m P s.val := by
    unfold higherEtaJetFunctional
    by_cases hle : m + 1 ≤ P.natDegree
    · have hsplit : Finset.range (P.natDegree + 1) =
          Finset.range (m + 1) ∪ Finset.Icc (m + 1) P.natDegree := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) P.natDegree) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have := Finset.mem_range.mp h1
        have := (Finset.mem_Icc.mp h2).1
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : (∑ j ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) *
            iteratedDeriv j RiemannGaussian.pairedEtaCore s.val) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hvanish j hjm, Complex.ofReal_zero, mul_zero, zero_mul]
      rw [hzero, zero_add]
    · have hemp : Finset.Icc (m + 1) P.natDegree = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.sum_empty]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
      rw [hvanish j hjm, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [htr, hjet_eq]
  ring

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(c * t))) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := c)
    (by have := n.cast_nonneg (α := ℝ); linarith) le_rfl hc
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

private lemma integrableOn_poly_abs_mul_exp_neg_Ioi (m : ℕ) (R : Polynomial ℝ)
    {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ m * |R.eval t| * Real.exp (-(c * t))) (Ioi (0 : ℝ)) := by
  have hdom : ∀ n : ℕ, IntegrableOn
      (fun t : ℝ => ∑ i ∈ Finset.range n,
        |R.coeff i| * (t ^ (m + i) * Real.exp (-(c * t)))) (Ioi (0 : ℝ)) := by
    intro n
    induction n with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi (0 : ℝ)))
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add ((integrableOn_pow_mul_exp_neg_Ioi (m + k) hc).const_mul |R.coeff k|)
  have hcont : Continuous (fun t : ℝ => t ^ m * |R.eval t| * Real.exp (-(c * t))) :=
    ((continuous_pow m).mul R.continuous.abs).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))
  refine (hdom (R.natDegree + 1)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnn : 0 ≤ t ^ m * |R.eval t| * Real.exp (-(c * t)) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hR_abs : |R.eval t| ≤ ∑ i ∈ Finset.range (R.natDegree + 1), |R.coeff i| * t ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le i)]
  calc t ^ m * |R.eval t| * Real.exp (-(c * t))
      ≤ t ^ m * (∑ i ∈ Finset.range (R.natDegree + 1), |R.coeff i| * t ^ i) *
          Real.exp (-(c * t)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_abs (pow_nonneg ht.le m)) (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (R.natDegree + 1),
          |R.coeff i| * (t ^ (m + i) * Real.exp (-(c * t))) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring

/-- Height-uniform continuum bound on the `k ≥ 1` tail of `oddPolyShiftTerm` for
`coalescedAntiderivFilter m R` across all `Re s ≥ σ₀`. -/
private lemma tsum_norm_oddPolyShiftTerm_succ_le_integral
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (m : ℕ) (R : Polynomial ℝ)
    {s : ℂ} (hs : σ₀ ≤ s.re) :
    (∑' k : ℕ, ‖oddPolyShiftTerm (coalescedAntiderivFilter m R) s (k + 1)‖) ≤
      (2 : ℝ) ^ σ₀ * ∫ t in Ioi (Real.log 3),
        t ^ m * |R.eval t| * Real.exp (-(σ₀ * t)) := by
  have hint_Ioi0 := integrableOn_poly_abs_mul_exp_neg_Ioi m R hσ₀
  have hint_log3 : IntegrableOn
      (fun t : ℝ => t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))) (Ioi (Real.log 3)) :=
    hint_Ioi0.mono_set (Ioi_subset_Ioi (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le)
  have hcont_int : Continuous (fun t : ℝ => t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))) :=
    ((continuous_pow m).mul R.continuous.abs).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))
  refine Real.tsum_le_of_sum_range_le (fun k => norm_nonneg _) fun K => ?_
  calc ∑ k ∈ Finset.range K, ‖oddPolyShiftTerm (coalescedAntiderivFilter m R) s (k + 1)‖
      ≤ ∑ k ∈ Finset.range K,
          (2 : ℝ) ^ σ₀ * ∫ t in Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ)..
            Real.log ((2 * (k + 2) + 1 : ℕ) : ℝ),
            t ^ m * |R.eval t| * Real.exp (-(σ₀ * t)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        set k' : ℕ := k + 1
        set u₁ : ℝ := Real.log ((2 * k' + 1 : ℕ) : ℝ)
        set u₂ : ℝ := Real.log ((2 * k' + 2 : ℕ) : ℝ)
        set u₃ : ℝ := Real.log ((2 * (k + 2) + 1 : ℕ) : ℝ)
        have hk1_pos : (0 : ℝ) < ((2 * k' + 1 : ℕ) : ℝ) := by positivity
        have hk1_ge1 : (1 : ℝ) ≤ ((2 * k' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * k' + 1)
        have hu1_nn : 0 ≤ u₁ := Real.log_nonneg hk1_ge1
        have hu12 : u₁ ≤ u₂ := Real.log_le_log hk1_pos
          (by exact_mod_cast (by omega : 2 * k' + 1 ≤ 2 * k' + 2))
        have hu23 : u₂ ≤ u₃ := Real.log_le_log (by positivity)
          (by exact_mod_cast (by omega : 2 * k' + 2 ≤ 2 * (k + 2) + 1))
        unfold oddPolyShiftTerm
        rw [← shiftedTaylorPoly_eval, ← shiftedTaylorPoly_eval,
          shiftedTaylorPoly_coalescedAntiderivFilter, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hk1_pos, Complex.neg_re]
        change |(polyAntideriv m R).eval u₂ - (polyAntideriv m R).eval u₁| *
            ((2 * k' + 1 : ℕ) : ℝ) ^ (-s.re) ≤ _
        have hrp_le : ((2 * k' + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_exponent_le hk1_ge1 (by linarith)
        rw [polyAntideriv_sub_eq_integral]
        have habs_int : |∫ t in u₁..u₂, t ^ m * R.eval t| ≤
            ∫ t in u₁..u₂, t ^ m * |R.eval t| := by
          refine (intervalIntegral.abs_integral_le_integral_abs hu12).trans (le_of_eq ?_)
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hu12] at ht
          rw [abs_mul, abs_of_nonneg (pow_nonneg (hu1_nn.trans ht.1) m)]
        have hstep1 : |∫ t in u₁..u₂, t ^ m * R.eval t| * ((2 * k' + 1 : ℕ) : ℝ) ^ (-s.re) ≤
            (2 : ℝ) ^ σ₀ * ∫ t in u₁..u₂, t ^ m * |R.eval t| * Real.exp (-(σ₀ * t)) := by
          calc |∫ t in u₁..u₂, t ^ m * R.eval t| * ((2 * k' + 1 : ℕ) : ℝ) ^ (-s.re)
              ≤ (∫ t in u₁..u₂, t ^ m * |R.eval t|) * ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) :=
                mul_le_mul habs_int hrp_le (Real.rpow_nonneg hk1_pos.le _)
                  (le_trans (abs_nonneg _) habs_int)
            _ = ∫ t in u₁..u₂, ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) * (t ^ m * |R.eval t|) := by
                rw [mul_comm, ← intervalIntegral.integral_const_mul]
            _ ≤ ∫ t in u₁..u₂, (2 : ℝ) ^ σ₀ * (t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))) := by
                refine intervalIntegral.integral_mono_on hu12
                  (((continuous_pow m).mul R.continuous.abs).const_mul _ |>.intervalIntegrable _ _)
                  ((hcont_int.const_mul _).intervalIntegrable _ _) fun t ht => ?_
                have hexp_le : Real.exp t ≤ 2 * ((2 * k' + 1 : ℕ) : ℝ) := by
                  calc Real.exp t ≤ Real.exp u₂ := Real.exp_le_exp.mpr ht.2
                    _ = ((2 * k' + 2 : ℕ) : ℝ) := Real.exp_log (by positivity)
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
                calc ((2 * k' + 1 : ℕ) : ℝ) ^ (-σ₀) * (t ^ m * |R.eval t|)
                    ≤ ((2 : ℝ) ^ σ₀ * Real.exp (-(σ₀ * t))) * (t ^ m * |R.eval t|) :=
                      mul_le_mul_of_nonneg_right hrpow_t
                        (mul_nonneg (pow_nonneg (hu1_nn.trans ht.1) m) (abs_nonneg _))
                  _ = (2 : ℝ) ^ σ₀ * (t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))) := by ring
            _ = (2 : ℝ) ^ σ₀ * ∫ t in u₁..u₂, t ^ m * |R.eval t| * Real.exp (-(σ₀ * t)) :=
                intervalIntegral.integral_const_mul _ _
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← sub_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_int.intervalIntegrable u₁ u₂) (hcont_int.intervalIntegrable u₂ u₃),
          add_sub_cancel_left]
        exact intervalIntegral.integral_nonneg hu23 fun t ht =>
          mul_nonneg (mul_nonneg (pow_nonneg ((hu1_nn.trans hu12).trans ht.1) m) (abs_nonneg _))
            (Real.exp_pos _).le
    _ = (2 : ℝ) ^ σ₀ * ∫ t in Real.log 3..Real.log ((2 * (K + 1) + 1 : ℕ) : ℝ),
          t ^ m * |R.eval t| * Real.exp (-(σ₀ * t)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (a := fun k : ℕ => Real.log ((2 * (k + 1) + 1 : ℕ) : ℝ)) (n := K)
          (fun k _ => hcont_int.intervalIntegrable _ _)
        simpa only [show ((2 * (0 + 1) + 1 : ℕ) : ℝ) = 3 by norm_num] using hadj
    _ ≤ (2 : ℝ) ^ σ₀ * ∫ t in Ioi (Real.log 3),
          t ^ m * |R.eval t| * Real.exp (-(σ₀ * t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle_end : Real.log 3 ≤ Real.log ((2 * (K + 1) + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * (K + 1) + 1))
        rw [intervalIntegral.integral_of_le hle_end]
        refine setIntegral_mono_set hint_log3 ?_ (LE.le.eventuallyLE Ioc_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : Real.log 3 < t)
        have ht0 : 0 ≤ t := le_trans (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le ht.le
        exact mul_nonneg (mul_nonneg (pow_nonneg ht0 m) (abs_nonneg _)) (Real.exp_pos _).le

/-! ### Part 2: Half-Line Exponential `L²` Polynomial Approximation of the Balanced Two-Step Pulse -/

/-- Balanced two-step pulse `g_m` on `(0, log 2] ∪ (log 2, log 3]` satisfying
`∫₀^{log 2} t^m g_m(t) dt = 1` and `∫₀^u t^m g_m(t) dt = 0` for all `u ≥ log 3`. -/
def twoStepPulse (m : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioc (0 : ℝ) (Real.log 2) then
    ((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1)
  else if t ∈ Set.Ioc (Real.log 2) (Real.log 3) then
    -(((m + 1 : ℕ) : ℝ) / ((Real.log 3) ^ (m + 1) - (Real.log 2) ^ (m + 1)))
  else 0

private lemma integral_pow_mul_twoStepPulse_log2 (m : ℕ) :
    (∫ t in (0 : ℝ)..Real.log 2, t ^ m * twoStepPulse m t) = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A₁ : ℝ := ((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1)
  rw [intervalIntegral.integral_of_le hlog2.le]
  have hcongr : ∫ t in Ioc (0 : ℝ) (Real.log 2), t ^ m * twoStepPulse m t =
      ∫ t in Ioc (0 : ℝ) (Real.log 2), t ^ m * A₁ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    unfold twoStepPulse
    rw [if_pos ht]
  rw [hcongr, ← intervalIntegral.integral_of_le hlog2.le]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.log 2),
      HasDerivAt (fun x : ℝ => A₁ * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (t ^ m * A₁) t := by
    intro t _
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine ((((hasDerivAt_id' t).pow (m + 1)).const_mul A₁).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_pow m).mul continuous_const).intervalIntegrable _ _)]
  dsimp only [A₁]
  have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (Real.log 2) ^ (m + 1) ≠ 0 := pow_ne_zero _ hlog2.ne'
  rw [zero_pow (by omega : m + 1 ≠ 0)]
  field_simp [hne1, hne2]
  ring

private lemma integral_pow_mul_twoStepPulse_eq_zero_of_ge_log3 (m : ℕ) {u : ℝ}
    (hu : Real.log 3 ≤ u) :
    (∫ t in (0 : ℝ)..u, t ^ m * twoStepPulse m t) = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log zero_lt_two (by norm_num)
  have hpow_lt : (Real.log 2) ^ (m + 1) < (Real.log 3) ^ (m + 1) :=
    pow_lt_pow_left₀ h23 hlog2.le (by omega)
  set A₂ : ℝ := ((m + 1 : ℕ) : ℝ) / ((Real.log 3) ^ (m + 1) - (Real.log 2) ^ (m + 1))
  have hint_on : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun t : ℝ => t ^ m * twoStepPulse m t) volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmeas_g : Measurable (twoStepPulse m) := by
      unfold twoStepPulse
      exact Measurable.ite measurableSet_Ioc measurable_const
        (Measurable.ite measurableSet_Ioc measurable_const measurable_const)
    set M_g : ℝ := |((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1)| + |A₂|
    refine (((continuous_pow m).abs.const_mul M_g).integrableOn_Ioc).mono'
      (((continuous_pow m).measurable.mul hmeas_g).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    have hgb : |twoStepPulse m t| ≤ M_g := by
      unfold twoStepPulse
      split_ifs <;> [linarith [abs_nonneg A₂];
        (rw [abs_neg]; linarith [abs_nonneg (((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1))]);
        (rw [abs_zero]; positivity)]
    calc |t ^ m| * |twoStepPulse m t| ≤ |t ^ m| * M_g :=
          mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
      _ = M_g * |t ^ m| := mul_comm _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_on 0 (Real.log 3) (hlog2.trans h23).le) (hint_on (Real.log 3) u hu),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hint_on 0 (Real.log 2) hlog2.le) (hint_on (Real.log 2) (Real.log 3) h23.le),
    integral_pow_mul_twoStepPulse_log2 m]
  have hmid : (∫ t in Real.log 2..Real.log 3, t ^ m * twoStepPulse m t) = -1 := by
    rw [intervalIntegral.integral_of_le h23.le]
    have hcongr : ∫ t in Ioc (Real.log 2) (Real.log 3), t ^ m * twoStepPulse m t =
        ∫ t in Ioc (Real.log 2) (Real.log 3), t ^ m * (-A₂) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      unfold twoStepPulse
      have hnot1 : t ∉ Set.Ioc (0 : ℝ) (Real.log 2) := fun h1 => not_lt.mpr h1.2 ht.1
      rw [if_neg hnot1, if_pos ht]
    rw [hcongr, ← intervalIntegral.integral_of_le h23.le]
    have hd : ∀ t ∈ Set.uIcc (Real.log 2) (Real.log 3),
        HasDerivAt (fun x : ℝ => -A₂ * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (t ^ m * (-A₂)) t := by
      intro t _
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine ((((hasDerivAt_id' t).pow (m + 1)).const_mul (-A₂)).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_pow m).mul continuous_const).intervalIntegrable _ _)]
    dsimp only [A₂]
    have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Real.log 3) ^ (m + 1) - (Real.log 2) ^ (m + 1) ≠ 0 := (sub_pos.mpr hpow_lt).ne'
    field_simp [hne1, hne2]
    ring
  have htail : (∫ t in Real.log 3..u, t ^ m * twoStepPulse m t) = 0 := by
    rw [intervalIntegral.integral_of_le hu]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    unfold twoStepPulse
    have hnot1 : t ∉ Set.Ioc (0 : ℝ) (Real.log 2) := fun h1 =>
      not_lt.mpr (h1.2.trans h23.le) ht.1
    have hnot2 : t ∉ Set.Ioc (Real.log 2) (Real.log 3) := fun h2 =>
      not_lt.mpr h2.2 ht.1
    rw [if_neg hnot1, if_neg hnot2, mul_zero]
  rw [hmid, htail]
  ring

private lemma real_part_poly (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℝ, ∀ x : ℝ, Q.eval x = (P.eval (x : ℂ)).re := by
  induction P using Polynomial.induction_on' with
  | add P T hp ht =>
    obtain ⟨Q, hQ⟩ := hp
    obtain ⟨S, hS⟩ := ht
    exact ⟨Q + S, fun x => by simp only [Polynomial.eval_add, Complex.add_re, hQ, hS]⟩
  | monomial k a =>
    refine ⟨Polynomial.monomial k a.re, fun x => ?_⟩
    simp only [Polynomial.eval_monomial, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Real polynomial `L²(e^{-γ t} dt)` approximation of `twoStepPulse m` on `(0, ∞)` (`γ > 0`)
via `HTGeometry.dense_polySubmodule`. -/
private lemma exists_real_poly_l2_close_twoStepPulse
    {γ : ℝ} (hγ : 0 < γ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : Polynomial ℝ,
      IntegrableOn (fun t : ℝ => Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)
        (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2) < δ := by
  classical
  let w_nn : ℝ → ℝ≥0 := fun t => ⟨Real.exp (-(γ * t)), (Real.exp_pos _).le⟩
  have hw_meas : Measurable w_nn :=
    (Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg)).subtype_mk
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μ : Measure ℝ := ν.withDensity (fun t => (w_nn t : ℝ≥0∞))
  have hfin_int : Integrable (fun t : ℝ => Real.exp (-(γ * t))) ν := by
    exact (exp_neg_integrableOn_Ioi 0 hγ).congr_fun (fun t _ => by simp [neg_mul]) measurableSet_Ioi
  haveI : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    have heq : ∫⁻ t, (w_nn t : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ t, Real.exp (-(γ * t)) ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfin_int
        (Eventually.of_forall fun t => (Real.exp_pos _).le)]
      refine lintegral_congr fun t => ?_
      exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
        (Subtype.ext (Real.coe_toNNReal _ (Real.exp_pos _).le).symm)
    rw [heq]
    exact ENNReal.ofReal_ne_top
  have ha : 0 < γ / 2 := half_pos hγ
  have hexp : Integrable (fun x : ℝ => Real.exp ((γ / 2) * |x|)) μ := by
    rw [integrable_withDensity_iff_integrable_smul hw_meas]
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-((γ / 2) * x))) (Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 ha).congr_fun (fun x _ => by simp [neg_mul]) measurableSet_Ioi
    refine h1.congr_fun (fun x (hx : 0 < x) => ?_) measurableSet_Ioi
    dsimp only [w_nn]
    rw [NNReal.smul_def, smul_eq_mul]
    change Real.exp (-((γ / 2) * x)) = Real.exp (-(γ * x)) * Real.exp ((γ / 2) * |x|)
    rw [abs_of_pos hx, ← Real.exp_add]
    congr 1; ring
  let χ : ℝ → ℂ := fun t => (twoStepPulse m t : ℂ)
  have hmeas_g : Measurable (twoStepPulse m) := by
    unfold twoStepPulse
    exact Measurable.ite measurableSet_Ioc measurable_const
      (Measurable.ite measurableSet_Ioc measurable_const measurable_const)
  set M_g : ℝ := |((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1)| +
    |((m + 1 : ℕ) : ℝ) / ((Real.log 3) ^ (m + 1) - (Real.log 2) ^ (m + 1))|
  have hχ : MemLp χ 2 μ := by
    refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hmeas_g).aestronglyMeasurable M_g ?_
    filter_upwards with t
    dsimp only [χ]
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold twoStepPulse
    split_ifs <;> [linarith [abs_nonneg (((m + 1 : ℕ) : ℝ) / ((Real.log 3) ^ (m + 1) - (Real.log 2) ^ (m + 1)))];
      (rw [abs_neg]; linarith [abs_nonneg (((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1))]);
      (rw [abs_zero]; positivity)]
  let v : Lp ℂ 2 μ := hχ.toLp χ
  obtain ⟨u, hclose, hu⟩ := Metric.dense_iff.mp (_root_.HTGeometry.dense_polySubmodule ha hexp) v
    (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
  obtain ⟨P_c, hPc⟩ := _root_.HTGeometry.exists_polynomial_of_mem_polySubmodule ha hexp hu
  obtain ⟨R, hR⟩ := real_part_poly P_c
  let F : ℝ → ℝ := fun x => ‖P_c.eval (x : ℂ) - χ x‖ ^ 2
  have agrees : (fun x => ‖(u - v) x‖ ^ 2) =ᵐ[μ] F := by
    filter_upwards [Lp.coeFn_sub u v, hPc, hχ.coeFn_toLp] with x hx hp hv
    dsimp only [F]
    rw [hx, Pi.sub_apply, hp, hv]
  have hmem := Lp.memLp (u - v)
  have hint_F : Integrable F μ :=
    ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr agrees
  have hnorm_sq : ‖u - v‖ ^ 2 = ∫ x, ‖(u - v) x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq (u - v), L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq ((u - v) x))
  have hsmall_F : (∫ x, F x ∂μ) < δ := by
    rw [← integral_congr_ae agrees, ← hnorm_sq]
    have hdist : ‖u - v‖ < Real.sqrt δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hclose
    exact (pow_lt_pow_left₀ hdist (norm_nonneg _) (by norm_num : 2 ≠ 0)).trans_eq
      (Real.sq_sqrt hδ.le)
  rw [integrable_withDensity_iff_integrable_smul hw_meas] at hint_F
  rw [integral_withDensity_eq_integral_smul hw_meas] at hsmall_F
  have hpt_le : ∀ t : ℝ,
      Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2 ≤ (w_nn t • F t) := by
    intro t
    change Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2 ≤
      Real.exp (-(γ * t)) * ‖P_c.eval (t : ℂ) - (twoStepPulse m t : ℂ)‖ ^ 2
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hre := Complex.abs_re_le_norm (P_c.eval (t : ℂ) - (twoStepPulse m t : ℂ))
    rw [Complex.sub_re, ← hR t, Complex.ofReal_re] at hre
    rw [← sq_abs (R.eval t - twoStepPulse m t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have hint_R : Integrable (fun t : ℝ => Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2) ν := by
    have hmeas_R : Measurable (fun t : ℝ => Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2) :=
      (Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg)).mul
        ((R.continuous.measurable.sub hmeas_g).pow_const 2)
    refine hint_F.mono' hmeas_R.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt_le t
  refine ⟨R, hint_R, (integral_mono_ae hint_R hint_F (Eventually.of_forall hpt_le)).trans_lt hsmall_F⟩

/-- **Master All-Multiplicity Coalesced-Filter Concentration & Shell-2 Localization Theorem:**
for every `σ₀ > 0`, `m : ℕ`, and `ε > 0`, there exists `P : Polynomial ℝ` vanishing to order
`≥ m + 1` at `-log 2` (`(shiftedTaylorPoly P).coeff j = 0` for all `j ≤ m`) with `P(0) = 1`,
such that across all `s ∈ ℂ` with `σ₀ ≤ Re s`:
1. `∑'_{k=0}^∞ ‖oddPolyShiftTerm P s (k + 1)‖ < ε`, `‖oddPolyShiftSeries P s - 1‖ < ε`, and
   `1 - ε < (oddPolyShiftSeries P s).re`,
2. `‖AdjacentEnergyFilter.trace P s - (1 - 2^{-s})‖ ≤ ε * ‖s‖`, and
3. `‖higherEtaJetFunctional m P s - (-2^{-s})‖ < ε * (1 + ‖s‖)`. -/
theorem exists_allMultiplicity_coalesced_filter_concentrated
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ,
      (∀ j ≤ m, (shiftedTaylorPoly P).coeff j = 0) ∧
      P.eval 0 = 1 ∧
      ∀ s : ℂ, (hs : σ₀ ≤ s.re) →
        (∑' k : ℕ, ‖oddPolyShiftTerm P s (k + 1)‖) < ε ∧
        ‖oddPolyShiftSeries P s - 1‖ < ε ∧
        1 - ε < (oddPolyShiftSeries P s).re ∧
        ‖AdjacentEnergyFilter.trace P ⟨s, lt_of_lt_of_le hσ₀ hs⟩ - (1 - (2 : ℂ) ^ (-s))‖ ≤
          ε * ‖s‖ ∧
        ‖higherEtaJetFunctional m P s - (-(2 : ℂ) ^ (-s))‖ < ε * (1 + ‖s‖) := by
  obtain ⟨γ, hγ_def⟩ : ∃ γ : ℝ, γ = σ₀ / 2 := ⟨σ₀ / 2, rfl⟩
  have hγ : 0 < γ := by rw [hγ_def]; exact half_pos hσ₀
  have hγ4 : 0 < γ / 2 := half_pos hγ
  have hint_K : IntegrableOn (fun t : ℝ => t ^ (2 * m) * Real.exp (-((γ / 2) * t))) (Ioi (0 : ℝ)) :=
    integrableOn_pow_mul_exp_neg_Ioi (2 * m) hγ4
  obtain ⟨K_m, hKm_def⟩ : ∃ K_m : ℝ,
      K_m = ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * Real.exp (-((γ / 2) * t)) := ⟨_, rfl⟩
  have hKm_nn : 0 ≤ K_m := by
    rw [hKm_def]
    exact setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) =>
      mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le
  have hsum_tail_pow : Summable (fun n : ℕ+ => ((2 * (n : ℕ) : ℕ) : ℝ) ^ (3 * γ / 4) *
      boltzmann (1 + σ₀) n) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) ^ (-(1 + 5 * σ₀ / 8))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h2 : Summable (fun n : ℕ+ => ((2 : ℝ) ^ (3 * γ / 4)) * ((n : ℕ) : ℝ) ^ (-(1 + 5 * σ₀ / 8))) :=
      (h1.comp_injective PNat.coe_injective).mul_left _
    refine h2.congr fun n => ?_
    have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    rw [show ((2 * (n : ℕ) : ℕ) : ℝ) = 2 * ((n : ℕ) : ℝ) by push_cast; ring,
      Real.mul_rpow zero_le_two hn_pos.le, boltzmann,
      show energy n = Real.log ((n : ℕ) : ℝ) by rfl,
      mul_comm (-(1 + σ₀)) (Real.log ((n : ℕ) : ℝ)),
      ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
    congr 2
    rw [hγ_def]; ring
  obtain ⟨S_tr, hStr_def⟩ : ∃ S_tr : ℝ,
      S_tr = ∑' n : ℕ+, ((2 * (n : ℕ) : ℕ) : ℝ) ^ (3 * γ / 4) * boltzmann (1 + σ₀) n := ⟨_, rfl⟩
  have hStr_nn : 0 ≤ S_tr := by
    rw [hStr_def]
    exact tsum_nonneg fun n =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (boltzmann_pos (1 + σ₀) n).le
  obtain ⟨C_tot, hC_def⟩ : ∃ C_tot : ℝ,
      C_tot = ((K_m + 1) / 2) * ((2 : ℝ) ^ (3 * γ / 4) + (2 : ℝ) ^ σ₀ + S_tr) + 1 := ⟨_, rfl⟩
  have hC_pos : 0 < C_tot := by rw [hC_def]; positivity
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (1 / 2 : ℝ) (ε / (2 * C_tot)) / C_tot := ⟨_, rfl⟩
  have hη_pos : 0 < η := by
    rw [hη_def]
    exact div_pos (lt_min (by norm_num) (div_pos hε (by positivity))) hC_pos
  obtain ⟨R, hint_err, herr_lt⟩ :=
    exists_real_poly_l2_close_twoStepPulse hγ m (sq_pos_of_pos hη_pos)
  -- Unified AM-GM antiderivative discrepancy bound on `[0, u]` for all `u ≥ 0`:
  have hantideriv_diff : ∀ {u : ℝ}, 0 ≤ u →
      |(polyAntideriv m R).eval u - ∫ t in (0 : ℝ)..u, t ^ m * twoStepPulse m t| ≤
        ((K_m + 1) / 2) * η * Real.exp ((3 * γ / 4) * u) := by
    intro u hu
    have hQ0 := polyAntideriv_eval_zero m R
    have hQ_int : (polyAntideriv m R).eval u = ∫ t in (0 : ℝ)..u, t ^ m * R.eval t := by
      have h := polyAntideriv_sub_eq_integral m R 0 u
      rwa [hQ0, sub_zero] at h
    have hmeas_g : Measurable (twoStepPulse m) := by
      unfold twoStepPulse
      exact Measurable.ite measurableSet_Ioc measurable_const
        (Measurable.ite measurableSet_Ioc measurable_const measurable_const)
    set M_g : ℝ := |((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1)| +
      |((m + 1 : ℕ) : ℝ) / ((Real.log 3) ^ (m + 1) - (Real.log 2) ^ (m + 1))|
    have hint_g_u : IntervalIntegrable (fun t : ℝ => t ^ m * twoStepPulse m t) volume 0 u := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
      refine (((continuous_pow m).abs.const_mul M_g).integrableOn_Ioc).mono'
        (((continuous_pow m).measurable.mul hmeas_g).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      have hgb : |twoStepPulse m t| ≤ M_g := by
        unfold twoStepPulse
        split_ifs <;> [linarith [abs_nonneg (((m + 1 : ℕ) : ℝ) / ((Real.log 3) ^ (m + 1) - (Real.log 2) ^ (m + 1)))];
          (rw [abs_neg]; linarith [abs_nonneg (((m + 1 : ℕ) : ℝ) / (Real.log 2) ^ (m + 1))]);
          (rw [abs_zero]; positivity)]
      calc |t ^ m| * |twoStepPulse m t| ≤ |t ^ m| * M_g :=
            mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
        _ = M_g * |t ^ m| := mul_comm _ _
    have hint_R_u : IntervalIntegrable (fun t : ℝ => t ^ m * R.eval t) volume 0 u :=
      ((continuous_pow m).mul R.continuous).intervalIntegrable 0 u
    rw [hQ_int, ← intervalIntegral.integral_sub hint_R_u hint_g_u]
    refine (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_
    rw [intervalIntegral.integral_of_le hu]
    have hdom_Ioi : IntegrableOn
        (fun t : ℝ => Real.exp ((3 * γ / 4) * u) *
          ((η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
            (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)))
        (Ioi (0 : ℝ)) :=
      ((hint_K.const_mul (η / 2)).add (hint_err.const_mul (1 / (2 * η)))).const_mul _
    have hpt_amgm : ∀ t ∈ Ioc (0 : ℝ) u,
        |t ^ m * R.eval t - t ^ m * twoStepPulse m t| ≤
          Real.exp ((3 * γ / 4) * u) *
            ((η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
              (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)) := by
      intro t ht
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le m)]
      set A : ℝ := t ^ m * Real.exp (-((γ / 4) * t))
      set B : ℝ := |R.eval t - twoStepPulse m t| * Real.exp (-((γ / 2) * t))
      have hamgm : A * B ≤ (η / 2) * A ^ 2 + (1 / (2 * η)) * B ^ 2 := by
        have hsq : 0 ≤ (η * A - B) ^ 2 := sq_nonneg _
        have h1 : 2 * η * (A * B) ≤ η ^ 2 * A ^ 2 + B ^ 2 := by linarith
        have h2η : 0 < 2 * η := by positivity
        have hdiv := (le_div_iff₀' h2η).mpr h1
        refine hdiv.trans (le_of_eq ?_)
        field_simp [hη_pos.ne']
      have hA_sq : A ^ 2 = t ^ (2 * m) * Real.exp (-((γ / 2) * t)) := by
        dsimp only [A]
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hB_sq : B ^ 2 = Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2 := by
        dsimp only [B]
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul, mul_comm]
        congr 2; push_cast; ring
      have hexp_u : 1 ≤ Real.exp ((3 * γ / 4) * u) *
          (Real.exp (-((γ / 4) * t)) * Real.exp (-((γ / 2) * t))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [ht.2, hγ])
      calc t ^ m * |R.eval t - twoStepPulse m t|
          ≤ t ^ m * |R.eval t - twoStepPulse m t| *
              (Real.exp ((3 * γ / 4) * u) *
                (Real.exp (-((γ / 4) * t)) * Real.exp (-((γ / 2) * t)))) :=
            le_mul_of_one_le_right (by positivity [ht.1.le]) hexp_u
        _ = Real.exp ((3 * γ / 4) * u) * (A * B) := by dsimp only [A, B]; ring
        _ ≤ Real.exp ((3 * γ / 4) * u) *
              ((η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
                (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)) := by
            rw [← hA_sq, ← hB_sq]
            exact mul_le_mul_of_nonneg_left hamgm (Real.exp_pos _).le
    have hint_diff_Ioc : IntegrableOn
        (fun t : ℝ => |t ^ m * R.eval t - t ^ m * twoStepPulse m t|) (Ioc (0 : ℝ) u) :=
      (hint_R_u.sub hint_g_u).abs.1
    calc ∫ t in Ioc (0 : ℝ) u, |t ^ m * R.eval t - t ^ m * twoStepPulse m t|
        ≤ ∫ t in Ioc (0 : ℝ) u,
            Real.exp ((3 * γ / 4) * u) *
              ((η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
                (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)) :=
          setIntegral_mono_on hint_diff_Ioc (hdom_Ioi.mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc hpt_amgm
      _ ≤ ∫ t in Ioi (0 : ℝ),
            Real.exp ((3 * γ / 4) * u) *
              ((η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
                (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)) := by
          refine setIntegral_mono_set hdom_Ioi ?_ (LE.le.eventuallyLE Ioc_subset_Ioi_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          positivity [ht.le]
      _ = Real.exp ((3 * γ / 4) * u) *
            ((η / 2) * K_m +
              (1 / (2 * η)) * ∫ t in Ioi (0 : ℝ),
                Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2) := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add (hint_K.const_mul _) (hint_err.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← hKm_def]
      _ ≤ Real.exp ((3 * γ / 4) * u) * ((η / 2) * K_m + (1 / (2 * η)) * η ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left herr_lt.le (by positivity : (0 : ℝ) ≤ 1 / (2 * η))))
            (Real.exp_pos _).le
      _ = ((K_m + 1) / 2) * η * Real.exp ((3 * γ / 4) * u) := by
          field_simp [hη_pos.ne']
  -- Also AM-GM bound on `∫_{Ioi (log 3)} t^m |R(t)| exp(-σ₀ t) dt`:
  have hshift_int_le :
      (∫ t in Ioi (Real.log 3), t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))) ≤
        ((K_m + 1) / 2) * η := by
    have hint_lhs : IntegrableOn
        (fun t : ℝ => t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))) (Ioi (Real.log 3)) :=
      (integrableOn_poly_abs_mul_exp_neg_Ioi m R hσ₀).mono_set
        (Ioi_subset_Ioi (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le)
    have hdom_Ioi : IntegrableOn
        (fun t : ℝ => (η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
          (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2))
        (Ioi (0 : ℝ)) :=
      (hint_K.const_mul (η / 2)).add (hint_err.const_mul (1 / (2 * η)))
    have hpt_log3 : ∀ t ∈ Ioi (Real.log 3),
        t ^ m * |R.eval t| * Real.exp (-(σ₀ * t)) ≤
          (η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
            (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2) := by
      intro t (ht : Real.log 3 < t)
      have ht0 : 0 < t := lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 3)) ht
      have hg0 : twoStepPulse m t = 0 := by
        unfold twoStepPulse
        have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log zero_lt_two (by norm_num)
        rw [if_neg (fun h1 => not_lt.mpr (h1.2.trans h23.le) ht),
          if_neg (fun h2 => not_lt.mpr h2.2 ht)]
      rw [hg0, sub_zero]
      set A : ℝ := t ^ m * Real.exp (-((γ / 4) * t))
      set B : ℝ := |R.eval t| * Real.exp (-((γ / 2) * t))
      have hamgm : A * B ≤ (η / 2) * A ^ 2 + (1 / (2 * η)) * B ^ 2 := by
        have hsq : 0 ≤ (η * A - B) ^ 2 := sq_nonneg _
        have h1 : 2 * η * (A * B) ≤ η ^ 2 * A ^ 2 + B ^ 2 := by linarith
        have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * η)).mpr h1
        refine hdiv.trans (le_of_eq ?_)
        field_simp [hη_pos.ne']
      have hA_sq : A ^ 2 = t ^ (2 * m) * Real.exp (-((γ / 2) * t)) := by
        dsimp only [A]
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hB_sq : B ^ 2 = Real.exp (-(γ * t)) * (R.eval t) ^ 2 := by
        dsimp only [B]
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul, mul_comm]
        congr 2; push_cast; ring
      have hexp_le : Real.exp (-(σ₀ * t)) ≤
          Real.exp (-((γ / 4) * t)) * Real.exp (-((γ / 2) * t)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [hγ_def]; linarith [mul_pos hσ₀ ht0]
      calc t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))
          ≤ t ^ m * |R.eval t| * (Real.exp (-((γ / 4) * t)) * Real.exp (-((γ / 2) * t))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity [ht0.le])
        _ = A * B := by dsimp only [A, B]; ring
        _ ≤ (η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
              (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t) ^ 2) := by
            rwa [← hA_sq, ← hB_sq]
    calc ∫ t in Ioi (Real.log 3), t ^ m * |R.eval t| * Real.exp (-(σ₀ * t))
        ≤ ∫ t in Ioi (Real.log 3),
            ((η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
              (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)) :=
          setIntegral_mono_on hint_lhs
            (hdom_Ioi.mono_set (Ioi_subset_Ioi (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le))
            measurableSet_Ioi hpt_log3
      _ ≤ ∫ t in Ioi (0 : ℝ),
            ((η / 2) * (t ^ (2 * m) * Real.exp (-((γ / 2) * t))) +
              (1 / (2 * η)) * (Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2)) := by
          refine setIntegral_mono_set hdom_Ioi ?_
            (LE.le.eventuallyLE
              (Ioi_subset_Ioi (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          positivity [ht.le]
      _ = (η / 2) * K_m +
            (1 / (2 * η)) * ∫ t in Ioi (0 : ℝ),
              Real.exp (-(γ * t)) * (R.eval t - twoStepPulse m t) ^ 2 := by
          rw [MeasureTheory.integral_add (hint_K.const_mul _) (hint_err.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← hKm_def]
      _ ≤ (η / 2) * K_m + (1 / (2 * η)) * η ^ 2 :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left herr_lt.le (by positivity : (0 : ℝ) ≤ 1 / (2 * η)))
      _ = ((K_m + 1) / 2) * η := by field_simp [hη_pos.ne']
  -- Normalize `P := v⁻¹ • coalescedAntiderivFilter m R` where `v = (polyAntideriv m R).eval (log 2)`:
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = (polyAntideriv m R).eval (Real.log 2) := ⟨_, rfl⟩
  have hCη_lt : C_tot * η ≤ min (1 / 2 : ℝ) (ε / (2 * C_tot)) := by
    rw [hη_def, mul_div_cancel₀ _ hC_pos.ne']
  have hCη_half : C_tot * η ≤ 1 / 2 := hCη_lt.trans (min_le_left _ _)
  have hCη_eps : C_tot * η ≤ ε / 2 := by
    refine (hCη_lt.trans (min_le_right _ _)).trans ?_
    have h1C : 1 ≤ C_tot := by
      rw [hC_def]
      have hnn : 0 ≤ ((K_m + 1) / 2) * ((2 : ℝ) ^ (3 * γ / 4) + (2 : ℝ) ^ σ₀ + S_tr) := by positivity
      linarith
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [hε]
  have hv_close : |v - 1| < 1 / 2 := by
    have hd := hantideriv_diff (Real.log_pos one_lt_two).le
    rw [← hv_def, integral_pow_mul_twoStepPulse_log2 m,
      show Real.exp ((3 * γ / 4) * Real.log 2) = (2 : ℝ) ^ (3 * γ / 4) by
        rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]] at hd
    have hlt_C : ((K_m + 1) / 2) * η * (2 : ℝ) ^ (3 * γ / 4) < C_tot * η := by
      rw [mul_right_comm _ η]
      refine mul_lt_mul_of_pos_right ?_ hη_pos
      rw [hC_def]
      have hnn : 0 ≤ ((K_m + 1) / 2) * ((2 : ℝ) ^ σ₀ + S_tr) := by positivity
      linarith
    exact lt_of_le_of_lt hd (lt_of_lt_of_le hlt_C hCη_half)
  have hv_gt_half : 1 / 2 < v := by linarith [(abs_lt.mp hv_close).1]
  have hv_pos : 0 < v := lt_trans (by norm_num) hv_gt_half
  have hvinv_le2 : v⁻¹ ≤ 2 := (inv_le_comm₀ hv_pos zero_lt_two).mpr (by simpa using hv_gt_half.le)
  obtain ⟨P, hP_def⟩ : ∃ P : Polynomial ℝ,
      P = Polynomial.C v⁻¹ * coalescedAntiderivFilter m R := ⟨_, rfl⟩
  have hP_shift : shiftedTaylorPoly P = Polynomial.C v⁻¹ * polyAntideriv m R := by
    unfold shiftedTaylorPoly
    rw [hP_def, Polynomial.mul_comp, Polynomial.C_comp, ← shiftedTaylorPoly,
      shiftedTaylorPoly_coalescedAntiderivFilter]
  have hP_vanish : ∀ j ≤ m, (shiftedTaylorPoly P).coeff j = 0 := by
    intro j hj
    rw [hP_shift, Polynomial.coeff_C_mul, polyAntideriv_coeff_eq_zero R hj, mul_zero]
  have hP_eval0 : P.eval 0 = 1 := by
    rw [hP_def, Polynomial.eval_mul, Polynomial.eval_C, coalescedAntiderivFilter_eval_zero,
      ← hv_def, inv_mul_cancel₀ hv_pos.ne']
  refine ⟨P, hP_vanish, hP_eval0, fun s hs => ?_⟩
  have hs0 : 0 < s.re := lt_of_lt_of_le hσ₀ hs
  -- 1. Shift tail `< ε`:
  have hterm_scale : ∀ k : ℕ,
      oddPolyShiftTerm P s k = ((v⁻¹ : ℝ) : ℂ) * oddPolyShiftTerm (coalescedAntiderivFilter m R) s k := by
    intro k
    unfold oddPolyShiftTerm
    rw [← shiftedTaylorPoly_eval P, ← shiftedTaylorPoly_eval P, hP_shift,
      ← shiftedTaylorPoly_eval (coalescedAntiderivFilter m R),
      ← shiftedTaylorPoly_eval (coalescedAntiderivFilter m R),
      shiftedTaylorPoly_coalescedAntiderivFilter]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have htail_lt : (∑' k : ℕ, ‖oddPolyShiftTerm P s (k + 1)‖) < ε := by
    have hnorm_scale : (fun k : ℕ => ‖oddPolyShiftTerm P s (k + 1)‖) =
        fun k : ℕ => v⁻¹ * ‖oddPolyShiftTerm (coalescedAntiderivFilter m R) s (k + 1)‖ := by
      ext k
      rw [hterm_scale (k + 1), norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
    rw [hnorm_scale, tsum_mul_left]
    have hbase := (tsum_norm_oddPolyShiftTerm_succ_le_integral hσ₀ m R hs).trans
      (mul_le_mul_of_nonneg_left hshift_int_le (by positivity))
    have hlt_C : (2 : ℝ) ^ σ₀ * (((K_m + 1) / 2) * η) < C_tot * η := by
      rw [show (2 : ℝ) ^ σ₀ * (((K_m + 1) / 2) * η) = (((K_m + 1) / 2) * (2 : ℝ) ^ σ₀) * η by ring]
      refine mul_lt_mul_of_pos_right ?_ hη_pos
      rw [hC_def]
      have hnn : 0 ≤ ((K_m + 1) / 2) * ((2 : ℝ) ^ (3 * γ / 4) + S_tr) := by positivity
      linarith
    have h1 : v⁻¹ * ((2 : ℝ) ^ σ₀ * (((K_m + 1) / 2) * η)) < 2 * (C_tot * η) := by
      have hm1 := mul_le_mul_of_nonneg_right hvinv_le2
        (by positivity : 0 ≤ (2 : ℝ) ^ σ₀ * (((K_m + 1) / 2) * η))
      linarith
    exact (mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hv_pos.le)).trans_lt
      (lt_of_lt_of_le h1 (by linarith [hCη_eps]))
  -- 2. `oddPolyShiftSeries P s - 1` norm `< ε` and `Re > 1 - ε`:
  have hk0_eq : oddPolyShiftTerm P s 0 = 1 := by
    unfold oddPolyShiftTerm
    rw [← shiftedTaylorPoly_eval P, ← shiftedTaylorPoly_eval P, hP_shift]
    simp only [Nat.zero_add, Nat.cast_one, Real.log_one, Polynomial.eval_mul,
      Polynomial.eval_C, polyAntideriv_eval_zero, mul_zero, sub_zero, Complex.ofReal_one,
      Complex.one_cpow, mul_one]
    have h1 : v⁻¹ * (polyAntideriv m R).eval (Real.log 2) = 1 := by
      rw [← hv_def]
      exact inv_mul_cancel₀ hv_pos.ne'
    exact_mod_cast h1
  have hsum_P : Summable (oddPolyShiftTerm P s) :=
    (adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift P le_rfl ⟨s, hs0⟩).1
  have hseries_sub : oddPolyShiftSeries P s - 1 = ∑' k : ℕ, oddPolyShiftTerm P s (k + 1) := by
    unfold oddPolyShiftSeries
    rw [hsum_P.tsum_eq_zero_add, hk0_eq, add_sub_cancel_left]
  have hseries_lt : ‖oddPolyShiftSeries P s - 1‖ < ε := by
    rw [hseries_sub]
    have hsum_shift : Summable (fun k : ℕ => ‖oddPolyShiftTerm P s (k + 1)‖) :=
      (summable_nat_add_iff (f := fun k : ℕ => ‖oddPolyShiftTerm P s k‖) 1).mpr hsum_P.norm
    exact (norm_tsum_le_tsum_norm hsum_shift).trans_lt htail_lt
  have hre_gt : 1 - ε < (oddPolyShiftSeries P s).re := by
    have hre_abs := (Complex.abs_re_le_norm (oddPolyShiftSeries P s - 1)).trans_lt hseries_lt
    rw [Complex.sub_re, Complex.one_re] at hre_abs
    linarith [(abs_lt.mp hre_abs).1]
  -- 3. `‖trace P s - (1 - 2^{-s})‖ ≤ ε * ‖s‖`:
  have htr_le :
      ‖AdjacentEnergyFilter.trace P ⟨s, hs0⟩ - (1 - (2 : ℂ) ^ (-s))‖ ≤ ε * ‖s‖ := by
    let a_pos : Set.Ioi (0 : ℝ) := ⟨σ₀, hσ₀⟩
    have ht_has : HasSum (AdjacentEnergyFilter.entry P s) (AdjacentEnergyFilter.trace P ⟨s, hs0⟩) := by
      rw [AdjacentEnergyFilter.trace_eq]
      exact (AdjacentEnergyFilter.entry_summable P ⟨s, hs0⟩).hasSum
    let atom : ℕ+ → ℂ := fun n => if n = 1 then AdjacentEnergyFilter.pair s 1 else 0
    have hheat2 : heat s 2 = (2 : ℂ) ^ (-s) := by
      rw [heat, energy, show ((2 : ℕ+).val : ℝ) = 2 by rfl,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.ofReal_log zero_le_two]
      congr 1; ring
    have hatom_has' : HasSum atom (1 - (2 : ℂ) ^ (-s)) := by
      have h1 : HasSum atom (AdjacentEnergyFilter.pair s 1) := hasSum_ite_eq 1 _
      rwa [AdjacentEnergyFilter.pair_one, hheat2] at h1
    have herr := ht_has.sub hatom_has'
    let maj : ℕ+ → ℝ := fun n =>
      v⁻¹ * (((K_m + 1) / 2) * η) * (((2 * (n : ℕ) : ℕ) : ℝ) ^ (3 * γ / 4) * boltzmann (1 + σ₀) n) * ‖s‖
    have hmaj_sum : Summable maj :=
      (hsum_tail_pow.mul_left (v⁻¹ * (((K_m + 1) / 2) * η))).mul_right ‖s‖
    have hpt_n : ∀ n : ℕ+, ‖AdjacentEnergyFilter.entry P s n - atom n‖ ≤ maj n := by
      intro n
      by_cases hn1 : n = 1
      · subst hn1
        have he1 : energy 1 = 0 := by simp [energy]
        simp only [AdjacentEnergyFilter.entry, atom, if_pos, he1, hP_eval0, Complex.ofReal_one,
          one_mul, sub_self, norm_zero]
        dsimp only [maj]
        positivity [boltzmann_pos (1 + σ₀) 1]
      · simp only [AdjacentEnergyFilter.entry, atom, if_neg hn1, sub_zero, norm_mul,
          Complex.norm_real, Real.norm_eq_abs]
        have hn1_nat : (n : ℕ) ≠ 1 := fun h => hn1 (Subtype.ext h)
        have h2n_ge4 : (3 : ℝ) ≤ ((2 * (n : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast (by have := n.pos; omega : 3 ≤ 2 * (n : ℕ))
        have he_n : energy n + Real.log 2 = Real.log ((2 * (n : ℕ) : ℕ) : ℝ) := by
          rw [energy, show ((2 * (n : ℕ) : ℕ) : ℝ) = 2 * ((n : ℕ) : ℝ) by push_cast; ring,
            Real.log_mul two_ne_zero (by exact_mod_cast n.pos.ne'), add_comm]
        have hP_en : P.eval (energy n) = v⁻¹ * (polyAntideriv m R).eval (Real.log ((2 * (n : ℕ) : ℕ) : ℝ)) := by
          simp only [hP_def, coalescedAntiderivFilter, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, he_n]
        have hu_log3 : Real.log 3 ≤ Real.log ((2 * (n : ℕ) : ℕ) : ℝ) :=
          Real.log_le_log (by norm_num) h2n_ge4
        have hu_nn : 0 ≤ Real.log ((2 * (n : ℕ) : ℕ) : ℝ) :=
          le_trans (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le hu_log3
        have hQ_bd := hantideriv_diff hu_nn
        rw [integral_pow_mul_twoStepPulse_eq_zero_of_ge_log3 m hu_log3, sub_zero,
          show Real.exp ((3 * γ / 4) * Real.log ((2 * (n : ℕ) : ℕ) : ℝ)) =
            ((2 * (n : ℕ) : ℕ) : ℝ) ^ (3 * γ / 4) by
            rw [Real.rpow_def_of_pos (by positivity), mul_comm]] at hQ_bd
        have hP_bd : |P.eval (energy n)| ≤
            v⁻¹ * (((K_m + 1) / 2) * η) * ((2 * (n : ℕ) : ℕ) : ℝ) ^ (3 * γ / 4) := by
          rw [hP_en, abs_mul, abs_of_pos (inv_pos.mpr hv_pos), mul_assoc]
          exact mul_le_mul_of_nonneg_left hQ_bd (inv_nonneg.mpr hv_pos.le)
        have hpair := AdjacentEnergyFilter.pair_bound a_pos ⟨s, hs0⟩ hs n
        calc |P.eval (energy n)| * ‖AdjacentEnergyFilter.pair s n‖
            ≤ (v⁻¹ * (((K_m + 1) / 2) * η) * ((2 * (n : ℕ) : ℕ) : ℝ) ^ (3 * γ / 4)) *
                (‖s‖ * boltzmann (1 + σ₀) n) :=
              mul_le_mul hP_bd hpair (norm_nonneg _) (by positivity)
          _ = maj n := by dsimp only [maj]; ring
    have htsum_le : ‖AdjacentEnergyFilter.trace P ⟨s, hs0⟩ - (1 - (2 : ℂ) ^ (-s))‖ ≤
        (v⁻¹ * (((K_m + 1) / 2) * η) * S_tr) * ‖s‖ := by
      calc ‖AdjacentEnergyFilter.trace P ⟨s, hs0⟩ - (1 - (2 : ℂ) ^ (-s))‖
          = ‖∑' n : ℕ+, (AdjacentEnergyFilter.entry P s n - atom n)‖ :=
            congrArg norm herr.tsum_eq.symm
        _ ≤ ∑' n : ℕ+, ‖AdjacentEnergyFilter.entry P s n - atom n‖ :=
            norm_tsum_le_tsum_norm herr.summable.norm
        _ ≤ ∑' n : ℕ+, maj n := herr.summable.norm.tsum_le_tsum hpt_n hmaj_sum
        _ = (v⁻¹ * (((K_m + 1) / 2) * η) * S_tr) * ‖s‖ := by
            dsimp only [maj]
            rw [tsum_mul_right, tsum_mul_left, ← hStr_def]
    refine htsum_le.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg s))
    have hcoeff_le : v⁻¹ * (((K_m + 1) / 2) * η) * S_tr ≤ 2 * (C_tot * η) := by
      have hm1 : v⁻¹ * (((K_m + 1) / 2) * η) * S_tr ≤ 2 * (((K_m + 1) / 2) * η * S_tr) := by
        have := mul_le_mul_of_nonneg_right hvinv_le2
          (by positivity : 0 ≤ ((K_m + 1) / 2) * η * S_tr)
        linarith
      have hm2 : ((K_m + 1) / 2) * η * S_tr ≤ C_tot * η := by
        rw [mul_right_comm _ η]
        refine mul_le_mul_of_nonneg_right ?_ hη_pos.le
        rw [hC_def]
        have hnn : 0 ≤ ((K_m + 1) / 2) * ((2 : ℝ) ^ (3 * γ / 4) + (2 : ℝ) ^ σ₀) := by positivity
        linarith
      linarith
    exact hcoeff_le.trans (by linarith [hCη_eps])
  -- 4. `‖higherEtaJetFunctional m P s - (-2^{-s})‖ < ε * (1 + ‖s‖)`:
  have hjet_lt : ‖higherEtaJetFunctional m P s - (-(2 : ℂ) ^ (-s))‖ < ε * (1 + ‖s‖) := by
    rw [higherEtaJetFunctional_eq_trace_sub_shift hP_vanish ⟨s, hs0⟩]
    have hid : AdjacentEnergyFilter.trace P ⟨s, hs0⟩ - oddPolyShiftSeries P s - (-(2 : ℂ) ^ (-s)) =
        (AdjacentEnergyFilter.trace P ⟨s, hs0⟩ - (1 - (2 : ℂ) ^ (-s))) -
          (oddPolyShiftSeries P s - 1) := by ring
    rw [hid]
    have htri := norm_sub_le
      (AdjacentEnergyFilter.trace P ⟨s, hs0⟩ - (1 - (2 : ℂ) ^ (-s)))
      (oddPolyShiftSeries P s - 1)
    linarith
  exact ⟨htail_lt, hseries_lt, hre_gt, htr_le, hjet_lt⟩

/-! ### Part 3: Unconditional All-Order Higher-Jet Support and Jet-Annihilated `RH` Equivalence -/

/-- **Unconditional infinite higher-jet support across `0 < Re s`:**
for **every** `s ∈ ℂ` with `0 < Re s` (including every nontrivial zeta zero of arbitrary
multiplicity) and **every** `m : ℕ`, there exists `j > m` with `η₂^{(j)}(s) ≠ 0`. -/
theorem exists_higher_iteratedDeriv_pairedEtaCore_ne_zero
    (m : ℕ) {s : ℂ} (hs0 : 0 < s.re) :
    ∃ j > m, iteratedDeriv j RiemannGaussian.pairedEtaCore s ≠ 0 := by
  set ε : ℝ := (2 : ℝ) ^ (-s.re) / (2 * (1 + ‖s‖))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨P, -, -, hP⟩ := exists_allMultiplicity_coalesced_filter_concentrated hs0 m hε_pos
  have hjet := (hP s le_rfl).2.2.2.2
  have h2_norm : ‖(-(2 : ℂ) ^ (-s))‖ = (2 : ℝ) ^ (-s.re) := by
    rw [norm_neg, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re]
  have hjet_ne : higherEtaJetFunctional m P s ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, h2_norm] at hjet
    have heps_mul : ε * (1 + ‖s‖) = (2 : ℝ) ^ (-s.re) / 2 := by
      dsimp only [ε]
      have h1s_ne : (1 : ℝ) + ‖s‖ ≠ 0 := by positivity
      field_simp [h1s_ne]
    rw [heps_mul] at hjet
    linarith [Real.rpow_pos_of_pos zero_lt_two (-s.re)]
  by_contra hall0
  push Not at hall0
  apply hjet_ne
  unfold higherEtaJetFunctional
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjm : j > m := (Finset.mem_Icc.mp hj).1
  rw [hall0 j hjm, mul_zero]

/-- **Universal jet-annihilated shell-2 mass recovery and `RiemannHypothesis` equivalence:**
for **every** annihilation order `m : ℕ`, there exists an `s`-independent sequence `P : ℕ → ℝ[X]`
whose Taylor expansion at `-log 2` vanishes on `0 ≤ j ≤ m` (`η₂, ..., η₂^{(m)}` annihilated
identically) such that:
1. for every `s` with `0 < Re s`, `higherEtaJetFunctional m (P k) s → -2^{-s}` and
   `2 ‖higherEtaJetFunctional m (P k) s‖² → 2^{1 - 2 Re s} = shellMass s 2`, and
2. `RiemannHypothesis` holds iff `2 ‖higherEtaJetFunctional m (P k) ρ‖² → 1` at every open-strip
   zero `ζ(ρ) = 0`. -/
theorem exists_universal_jetAnnihilated_shell2_recovery_and_rh_criterion (m : ℕ) :
    ∃ P : ℕ → Polynomial ℝ,
      (∀ k : ℕ, ∀ j ≤ m, (shiftedTaylorPoly (P k)).coeff j = 0) ∧
      (∀ s : ℂ, 0 < s.re →
        Tendsto (fun k : ℕ => higherEtaJetFunctional m (P k) s) atTop (𝓝 (-(2 : ℂ) ^ (-s))) ∧
        Tendsto (fun k : ℕ => 2 * ‖higherEtaJetFunctional m (P k) s‖ ^ 2) atTop
          (𝓝 (shellMass s 2))) ∧
      (RiemannHypothesis ↔
        ∀ s : OpenStrip, riemannZeta s.val = 0 →
          Tendsto (fun k : ℕ => 2 * ‖higherEtaJetFunctional m (P k) s.val‖ ^ 2) atTop (𝓝 1)) := by
  have hstep : ∀ k : ℕ, ∃ Q : Polynomial ℝ,
      (∀ j ≤ m, (shiftedTaylorPoly Q).coeff j = 0) ∧
      ∀ s : ℂ, (1 / ((k : ℝ) + 1)) ≤ s.re →
        ‖higherEtaJetFunctional m Q s - (-(2 : ℂ) ^ (-s))‖ <
          (1 / ((k : ℝ) + 1)) * (1 + ‖s‖) := by
    intro k
    have hk_pos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    obtain ⟨Q, hvan, -, hQ⟩ :=
      exists_allMultiplicity_coalesced_filter_concentrated hk_pos m hk_pos
    exact ⟨Q, hvan, fun s hs => (hQ s hs).2.2.2.2⟩
  choose P hvan hclose using hstep
  have hconv : ∀ s : ℂ, 0 < s.re →
      Tendsto (fun k : ℕ => higherEtaJetFunctional m (P k) s) atTop (𝓝 (-(2 : ℂ) ^ (-s))) ∧
      Tendsto (fun k : ℕ => 2 * ‖higherEtaJetFunctional m (P k) s‖ ^ 2) atTop
        (𝓝 (shellMass s 2)) := by
    intro s hs0
    have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have herr0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) * (1 + ‖s‖)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hinv0.mul_const (1 + ‖s‖)
    have hjet_lim : Tendsto (fun k : ℕ => higherEtaJetFunctional m (P k) s) atTop
        (𝓝 (-(2 : ℂ) ^ (-s))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr0
      filter_upwards [hinv0.eventually (Iio_mem_nhds hs0)] with k hk
      exact (hclose k s hk.le).le
    have hmass_eq : 2 * ‖(-(2 : ℂ) ^ (-s))‖ ^ 2 = shellMass s 2 := by
      have hheat2 : heat s 2 = (2 : ℂ) ^ (-s) := by
        rw [heat, energy, show ((2 : ℕ+).val : ℝ) = 2 by rfl,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.ofReal_log zero_le_two]
        congr 1; ring
      rw [norm_neg, ← hheat2, show (2 : ℝ) = ((2 : ℕ+).val : ℝ) by rfl, ← shellMass_eq]
    have hmass_lim : Tendsto (fun k : ℕ => 2 * ‖higherEtaJetFunctional m (P k) s‖ ^ 2) atTop
        (𝓝 (shellMass s 2)) := by
      rw [← hmass_eq]
      exact ((hjet_lim.norm).pow 2).const_mul 2
    exact ⟨hjet_lim, hmass_lim⟩
  have hmass_iff : ∀ s : ℂ, shellMass s 2 = 1 ↔ s.re = 1 / 2 := by
    intro s
    have he : energy 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < (2 : ℕ+).val)).ne'
    rw [shellMass, Real.exp_eq_one_iff, mul_eq_zero, or_iff_left he]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨P, hvan, hconv, ?_⟩
  rw [rh_iff_trace_zero_forces_isometry]
  refine forall_congr' fun s => ?_
  rw [adjacentTrace_zero_iff, split_isometric_iff, ← hmass_iff s.val]
  refine imp_congr_right fun _ => ?_
  have hlim := (hconv s.val s.property.1).2
  exact ⟨fun heq => by rwa [heq] at hlim, fun h1 => tendsto_nhds_unique hlim h1⟩

#print axioms polyAntideriv_coeff_eq_zero
#print axioms polyAntideriv_sub_eq_integral
#print axioms higherEtaJetFunctional_eq_trace_sub_shift
#print axioms exists_allMultiplicity_coalesced_filter_concentrated
#print axioms exists_higher_iteratedDeriv_pairedEtaCore_ne_zero
#print axioms exists_universal_jetAnnihilated_shell2_recovery_and_rh_criterion

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet
