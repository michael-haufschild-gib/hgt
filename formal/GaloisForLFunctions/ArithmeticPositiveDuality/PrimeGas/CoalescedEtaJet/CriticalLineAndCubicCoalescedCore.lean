import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Coalesced-Node Odd-Harmonic Positivity on `Re s ≥ 1 / 2` (`m = 2`) and `Re s ≥ 3 / 4` (`m = 3`)

Pure-analytic core establishing three self-contained theorems for higher-order coalesced-node
polynomial detectors `P_{(m, r, a)}(X) = (X + log 2)^m (1 - a (X + log 2))^r`:

1. **General Antitone Polynomial-Laplace ODE Positivity (`antitone_and_nonneg_polySum_mul_exp`):**
   for any finite polynomial `G(u) = ∑_{j=0}^d c_j u^j`, decay rate `σ₀ > 0`, threshold `u_star`,
   and continuous forcing `R` satisfying `σ₀ G(u) - G'(u) = R(u)` with `R(u) ≥ 0` on `[u_star, ∞)`,
   `u ↦ G(u) exp(-σ₀ u)` is antitone on `[u_star, ∞)`, tends to `0` at `+∞`, and satisfies
   `0 ≤ G(u) exp(-σ₀ u)` and `0 ≤ G(u)` for all `u ≥ u_star`.
2. **Full Right-Half-Plane (`1 / 2 ≤ Re s`) Quadratic Coalesced-Node Positivity
   (`re_coreShiftedOddSeries_criticalLineCoalesced_gt_one_div_36`):**
   for `Q_{(2, 9)}(u) = u^2 (1 - (3 / 40) u)^9` (vanishing to order `2` at `u = 0`) and every
   `s : ℂ` with `1 / 2 ≤ s.re` and arbitrary `s.im ∈ ℝ`, `coreShiftedOddTerm Q_{(2, 9)} s` is
   norm-summable and `(1 / 36 : ℝ) < (coreShiftedOddSeries Q_{(2, 9)} s).re`.
3. **Triple-Jet (`m = 3`) Cubic Coalesced-Node Positivity on `3 / 4 ≤ Re s`
   (`re_coreShiftedOddSeries_cubicCoalesced_gt_one_div_45`):**
   for `Q_{(3, 17)}(u) = u^3 (1 - (3 / 40) u)^17` (vanishing to order `3` at `u = 0`) and every
   `s : ℂ` with `3 / 4 ≤ s.re` and arbitrary `s.im ∈ ℝ`, `coreShiftedOddTerm Q_{(3, 17)} s` is
   norm-summable and `(1 / 45 : ℝ) < (coreShiftedOddSeries Q_{(3, 17)} s).re`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet

open Filter Finset MeasureTheory Real Set
open scoped Topology BigOperators

/-! ### Part 1: Parametric Coalesced Shifted Polynomials and Binomial Taylor Coefficients -/

/-- Shifted coalesced-node polynomial `Q_{(m, r, a)}(u) = u^m (1 - a u)^r`, vanishing to order `m`
at `u = 0` with damping node at `u = 1 / a` of multiplicity `r`. -/
def coalescedShiftedPoly (m r : ℕ) (a : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ m * (1 - Polynomial.C a * Polynomial.X) ^ r

/-- Shifted coalesced-node filter `P_{(m, r, a)}(X) = (X + log 2)^m (1 - a (X + log 2))^r`. -/
def coalescedFilter (m r : ℕ) (a : ℝ) : Polynomial ℝ :=
  (coalescedShiftedPoly m r a).comp (Polynomial.X + Polynomial.C (Real.log 2))

/-- Minimal-degree single-node quadratic coalesced filter achieving strict infinite-horizon
positivity across the entire critical half-plane `1 / 2 ≤ Re s`:
`P_{(2, 9)}(X) = (X + log 2)^2 (1 - (3 / 40)(X + log 2))^9` (`deg = 11`). -/
def criticalLineCoalescedShiftedPoly : Polynomial ℝ :=
  coalescedShiftedPoly 2 9 (3 / 40)

/-- Critical-line quadratic coalesced filter `P_{(2, 9)}(X)`. -/
def criticalLineCoalescedFilter : Polynomial ℝ :=
  coalescedFilter 2 9 (3 / 40)

/-- Cubic (`m = 3`, `ζ, ζ', ζ''`-annihilating) coalesced shifted polynomial
`Q_{(3, 17)}(u) = u^3 (1 - (3 / 40) u)^17` (`deg = 20`), peaking at `u = 2`. -/
def cubicCoalescedShiftedPoly : Polynomial ℝ :=
  coalescedShiftedPoly 3 17 (3 / 40)

/-- Cubic (`m = 3`) coalesced filter `P_{(3, 17)}(X)`. -/
def cubicCoalescedFilter : Polynomial ℝ :=
  coalescedFilter 3 17 (3 / 40)

/-- Explicit binomial expansion of `coalescedShiftedPoly m r a`:
`u^m (1 - a u)^r = ∑_{k=0}^r C(r, k) (-a)^k u^{m + k}`. -/
theorem coalescedShiftedPoly_eq_sum (m r : ℕ) (a : ℝ) :
    coalescedShiftedPoly m r a =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C ((Nat.choose r k : ℝ) * (-a) ^ k) * Polynomial.X ^ (m + k) := by
  unfold coalescedShiftedPoly
  have h1 : (1 : Polynomial ℝ) - Polynomial.C a * Polynomial.X =
      Polynomial.C (-a) * Polynomial.X + 1 := by
    rw [Polynomial.C_neg, neg_mul, sub_eq_neg_add]
  rw [h1, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, mul_pow, ← Polynomial.C_eq_natCast]
  calc Polynomial.X ^ m * ((Polynomial.C (-a) ^ k * Polynomial.X ^ k) *
          Polynomial.C (Nat.choose r k : ℝ))
      = (Polynomial.C (Nat.choose r k : ℝ) * Polynomial.C (-a) ^ k) *
          (Polynomial.X ^ m * Polynomial.X ^ k) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = Polynomial.C ((Nat.choose r k : ℝ) * (-a) ^ k) * Polynomial.X ^ (m + k) := by
        rw [← Polynomial.C_pow, ← Polynomial.C_mul, pow_add]

/-- Exact Taylor coefficients of `coalescedShiftedPoly m r a`: vanishes identically for `j < m` and
`j > m + r`, and equals `C(r, j - m) (-a)^{j - m}` for `m ≤ j ≤ m + r`. -/
theorem coalescedShiftedPoly_coeff (m r : ℕ) (a : ℝ) (j : ℕ) :
    (coalescedShiftedPoly m r a).coeff j =
      if m ≤ j ∧ j ≤ m + r then (Nat.choose r (j - m) : ℝ) * (-a) ^ (j - m) else 0 := by
  rw [coalescedShiftedPoly_eq_sum, Polynomial.finsetSum_coeff]
  split_ifs with hj
  · obtain ⟨hlo, hhi⟩ := hj
    rw [Finset.sum_eq_single (j - m)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_pos (by omega : j = m + (j - m)), mul_one]
    · intro k _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (by omega : ¬(j = m + k)), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ r := by have := Finset.mem_range.mp hk; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg (by omega : ¬(j = m + k)), mul_zero]

theorem coalescedShiftedPoly_natDegree_le (m r : ℕ) (a : ℝ) :
    (coalescedShiftedPoly m r a).natDegree ≤ m + r := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coalescedShiftedPoly_coeff, if_neg (by omega)]

theorem coalescedFilter_natDegree_le (m r : ℕ) (a : ℝ) :
    (coalescedFilter m r a).natDegree ≤ m + r := by
  unfold coalescedFilter
  calc ((coalescedShiftedPoly m r a).comp
          (Polynomial.X + Polynomial.C (Real.log 2))).natDegree
      ≤ (coalescedShiftedPoly m r a).natDegree *
          (Polynomial.X + Polynomial.C (Real.log 2)).natDegree := Polynomial.natDegree_comp_le
    _ ≤ (m + r) * 1 := Nat.mul_le_mul (coalescedShiftedPoly_natDegree_le m r a)
          (Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le
            ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)))
    _ = m + r := Nat.mul_one (m + r)

theorem coalescedFilter_comp_sub_log_two (m r : ℕ) (a : ℝ) :
    (coalescedFilter m r a).comp (Polynomial.X - Polynomial.C (Real.log 2)) =
      coalescedShiftedPoly m r a := by
  have hid :
      (Polynomial.X + Polynomial.C (Real.log 2)).comp
          (Polynomial.X - Polynomial.C (Real.log 2)) =
        (Polynomial.X : Polynomial ℝ) := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel]
  unfold coalescedFilter
  rw [Polynomial.comp_assoc, hid, Polynomial.comp_X]

/-! ### Part 2: General Antitone Polynomial-Laplace ODE Positivity -/

/-- Finite polynomial sum `G(u) = ∑_{j=0}^d c_j u^j`. -/
def polySum (d : ℕ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), c j * u ^ j

/-- Formal derivative `G'(u) = ∑_{j=0}^{d-1} (j + 1) c_{j+1} u^j` of `polySum d c`. -/
def polySumDeriv (d : ℕ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, ((j + 1 : ℕ) : ℝ) * c (j + 1) * u ^ j

theorem hasDerivAt_polySum (d : ℕ) (c : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (polySum d c) (polySumDeriv d c u) u := by
  induction d with
  | zero =>
    have hfun : polySum 0 c = fun _ => c 0 := by
      ext x; simp [polySum]
    rw [hfun]
    simpa [polySumDeriv] using hasDerivAt_const u (c 0)
  | succ d ih =>
    have hfun : polySum (d + 1) c = fun x => polySum d c x + c (d + 1) * x ^ (d + 1) := by
      ext x; simp [polySum, Finset.sum_range_succ]
    rw [hfun]
    have hpow : HasDerivAt (fun x : ℝ => c (d + 1) * x ^ (d + 1))
        (((d + 1 : ℕ) : ℝ) * c (d + 1) * u ^ d) u :=
      (((hasDerivAt_id' u).pow (d + 1)).const_mul (c (d + 1))).congr_deriv
        (by simp only [Nat.add_sub_cancel]; ring)
    refine (ih.add hpow).congr_deriv ?_
    simp only [polySumDeriv, Finset.sum_range_succ]

private theorem tendsto_pow_mul_exp_neg_const (n : ℕ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-σ₀ * x)) atTop (𝓝 0) := by
  have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hmul : Tendsto (fun x : ℝ => σ₀ * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hσ₀ tendsto_id
  have hcomp : Tendsto (fun x : ℝ => (σ₀ * x) ^ n * Real.exp (-(σ₀ * x))) atTop (𝓝 0) :=
    hbase.comp hmul
  have hscale : Tendsto (fun x : ℝ => (σ₀ ^ n)⁻¹ * ((σ₀ * x) ^ n * Real.exp (-(σ₀ * x))))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul (σ₀ ^ n)⁻¹
  refine hscale.congr fun x => ?_
  have hσ_ne : σ₀ ≠ 0 := hσ₀.ne'
  rw [mul_pow, mul_assoc (σ₀ ^ n), inv_mul_cancel_left₀ (pow_ne_zero n hσ_ne), neg_mul]

/-- **General Antitone Polynomial-Laplace ODE Positivity (`antitone_and_nonneg_polySum_mul_exp`):**
if `G = polySum d c` satisfies `σ₀ G(u) - G'(u) = R(u)` (`σ₀ > 0`) with continuous `R` and
`R(u) ≥ 0` on `[u_star, ∞)`, then `u ↦ G(u) exp(-σ₀ u)` is antitone on `[u_star, ∞)` and
nonnegative (`0 ≤ G(u) exp(-σ₀ u)` and `0 ≤ G(u)`) for all `u ≥ u_star`. -/
theorem antitone_and_nonneg_polySum_mul_exp (d : ℕ) (c : ℕ → ℝ)
    {σ₀ u_star : ℝ} (hσ₀ : 0 < σ₀) {R : ℝ → ℝ} (hR_cont : Continuous R)
    (hode : ∀ u : ℝ, σ₀ * polySum d c u - polySumDeriv d c u = R u)
    (hR_nn : ∀ {u : ℝ}, u_star ≤ u → 0 ≤ R u) :
    (∀ u : ℝ, HasDerivAt (fun x => -polySum d c x * Real.exp (-σ₀ * x))
      (R u * Real.exp (-σ₀ * u)) u) ∧
    (∀ {a b : ℝ}, u_star ≤ a → a ≤ b →
      polySum d c b * Real.exp (-σ₀ * b) ≤ polySum d c a * Real.exp (-σ₀ * a)) ∧
    (∀ {u : ℝ}, u_star ≤ u →
      0 ≤ polySum d c u * Real.exp (-σ₀ * u) ∧ 0 ≤ polySum d c u) := by
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun x => -polySum d c x * Real.exp (-σ₀ * x))
        (R u * Real.exp (-σ₀ * u)) u := by
    intro u
    have hdG := (hasDerivAt_polySum d c u).neg
    have hdE : HasDerivAt (fun x => Real.exp (-σ₀ * x)) (-σ₀ * Real.exp (-σ₀ * u)) u := by
      simpa only [mul_one] using
        (((hasDerivAt_id' u).const_mul (-σ₀)).exp).congr_deriv (by ring)
    refine (hdG.mul hdE).congr_deriv ?_
    calc -polySumDeriv d c u * Real.exp (-σ₀ * u) +
            -polySum d c u * (-σ₀ * Real.exp (-σ₀ * u))
        = (σ₀ * polySum d c u - polySumDeriv d c u) * Real.exp (-σ₀ * u) := by ring
      _ = R u * Real.exp (-σ₀ * u) := by rw [hode u]
  have hanti : ∀ {a b : ℝ}, u_star ≤ a → a ≤ b →
      polySum d c b * Real.exp (-σ₀ * b) ≤ polySum d c a * Real.exp (-σ₀ * a) := by
    intro a b ha hab
    let φ : ℝ → ℝ := fun u => R u * Real.exp (-σ₀ * u)
    have hφ_cont : Continuous φ :=
      hR_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := b)
      (f := fun x => -polySum d c x * Real.exp (-σ₀ * x)) (f' := φ)
      (fun u _ => hderiv u) (hφ_cont.intervalIntegrable a b)
    have hnn : 0 ≤ ∫ u in a..b, φ u :=
      intervalIntegral.integral_nonneg hab fun u hu =>
        mul_nonneg (hR_nn (ha.trans hu.1)) (Real.exp_pos _).le
    linarith only [hftc, hnn]
  have htend : Tendsto (fun x : ℝ => polySum d c x * Real.exp (-σ₀ * x)) atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun x : ℝ => ∑ j ∈ Finset.range (d + 1), c j * (x ^ j * Real.exp (-σ₀ * x)))
        atTop (𝓝 (∑ j ∈ Finset.range (d + 1), c j * 0)) :=
      tendsto_finsetSum _ fun j _ => (tendsto_pow_mul_exp_neg_const j hσ₀).const_mul (c j)
    simp only [mul_zero, Finset.sum_const_zero] at hsum
    refine hsum.congr fun x => ?_
    unfold polySum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨hderiv, hanti, fun {u} hu => ?_⟩
  have hseq_tend :
      Tendsto (fun n : ℕ => polySum d c (u + (n : ℝ)) * Real.exp (-σ₀ * (u + (n : ℝ))))
        atTop (𝓝 0) :=
    htend.comp (Filter.tendsto_atTop_add_const_left _ u tendsto_natCast_atTop_atTop)
  have hseq_le : ∀ n : ℕ,
      polySum d c (u + (n : ℝ)) * Real.exp (-σ₀ * (u + (n : ℝ))) ≤
        polySum d c u * Real.exp (-σ₀ * u) :=
    fun n => hanti hu (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hF_nn : 0 ≤ polySum d c u * Real.exp (-σ₀ * u) :=
    le_of_tendsto' hseq_tend hseq_le
  have hG_nn : 0 ≤ polySum d c u := by
    by_contra hlt
    rw [not_le] at hlt
    linarith [mul_neg_of_neg_of_pos hlt (Real.exp_pos (-σ₀ * u)), hF_nn]
  exact ⟨hF_nn, hG_nn⟩

/-! ### Part 3: Parametric Coalesced Derivative, Monotonicity, and Odd-Harmonic Series -/

/-- Real evaluation function `u^m (1 - a u)^r` of `coalescedShiftedPoly m r a`. -/
def coalescedFn (m r : ℕ) (a u : ℝ) : ℝ :=
  u ^ m * (1 - a * u) ^ r

/-- Derivative `u^{m-1} (1 - a u)^{r-1} (m - (m + r) a u)` of `coalescedFn m r a` (`m, r ≥ 1`). -/
def coalescedFnDeriv (m r : ℕ) (a u : ℝ) : ℝ :=
  u ^ (m - 1) * (1 - a * u) ^ (r - 1) * ((m : ℝ) - ((m + r : ℕ) : ℝ) * a * u)

theorem coalescedShiftedPoly_eval_eq (m r : ℕ) (a u : ℝ) :
    (coalescedShiftedPoly m r a).eval u = coalescedFn m r a u := by
  unfold coalescedShiftedPoly coalescedFn
  simp

theorem hasDerivAt_coalescedFn {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (a u : ℝ) :
    HasDerivAt (coalescedFn m r a) (coalescedFnDeriv m r a u) u := by
  rcases Nat.exists_eq_add_one.mpr hm with ⟨m', rfl⟩
  rcases Nat.exists_eq_add_one.mpr hr with ⟨r', rfl⟩
  unfold coalescedFn
  have hd1 : HasDerivAt (fun x : ℝ => x ^ (m' + 1))
      (((m' + 1 : ℕ) : ℝ) * u ^ m') u :=
    ((hasDerivAt_id' u).pow (m' + 1)).congr_deriv (by simp only [Nat.add_sub_cancel]; ring)
  have hd_lin : HasDerivAt (fun x : ℝ => 1 - a * x) (-a) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul a)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => (1 - a * x) ^ (r' + 1))
      (((r' + 1 : ℕ) : ℝ) * (1 - a * u) ^ r' * (-a)) u := by
    have h := hd_lin.pow (r' + 1)
    exact h.congr_deriv (by simp only [Nat.add_sub_cancel])
  refine (hd1.mul hd2).congr_deriv ?_
  unfold coalescedFnDeriv
  simp only [Nat.add_sub_cancel]
  push_cast
  calc ((m' : ℝ) + 1) * u ^ m' * (1 - a * u) ^ (r' + 1) +
          u ^ (m' + 1) * (((r' : ℝ) + 1) * (1 - a * u) ^ r' * (-a))
      = u ^ m' * (1 - a * u) ^ r' *
          (((m' : ℝ) + 1) * (1 - a * u) - a * ((r' : ℝ) + 1) * u) := by
        simp only [pow_succ]; ring
    _ = _ := by ring

/-- When `r = 2 * k + 1` is odd and `a > 0`, `coalescedFn m (2 * k + 1) a` is monotone
nondecreasing on `[0, m / ((m + 2k + 1) a)]` and antitone on `[m / ((m + 2k + 1) a), ∞)`. -/
theorem coalescedFn_odd_monotone_and_antitone {m k : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    let u_star : ℝ := (m : ℝ) / (((m + (2 * k + 1) : ℕ) : ℝ) * a)
    (∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ u_star →
      coalescedFn m (2 * k + 1) a x ≤ coalescedFn m (2 * k + 1) a y) ∧
    (∀ {x y : ℝ}, u_star ≤ x → x ≤ y →
      coalescedFn m (2 * k + 1) a y ≤ coalescedFn m (2 * k + 1) a x) := by
  intro u_star
  have hr : 1 ≤ 2 * k + 1 := by omega
  have hden_pos : 0 < ((m + (2 * k + 1) : ℕ) : ℝ) * a :=
    mul_pos (by exact_mod_cast (by omega : 0 < m + (2 * k + 1))) ha
  have hustar_nn : 0 ≤ u_star := div_nonneg (Nat.cast_nonneg m) hden_pos.le
  have hsq_even : ∀ u : ℝ, 0 ≤ (1 - a * u) ^ (2 * k) := fun u => by
    rw [pow_mul]; exact ( sq_nonneg (1 - a * u) |> fun h => pow_nonneg h k )
  refine ⟨fun {x y} hx hxy hy => ?_, fun {x y} hx hxy => ?_⟩
  · have hI : IntervalIntegrable (coalescedFnDeriv m (2 * k + 1) a) volume x y := by
      unfold coalescedFnDeriv; exact (by fun_prop : Continuous _).intervalIntegrable x y
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_coalescedFn hm hr a u) hI
    have hnn : 0 ≤ ∫ u in x..y, coalescedFnDeriv m (2 * k + 1) a u :=
      intervalIntegral.integral_nonneg hxy fun u hu => by
        have hu0 : 0 ≤ u := hx.trans hu.1
        have hu_le : u ≤ u_star := hu.2.trans hy
        have hlin : 0 ≤ (m : ℝ) - ((m + (2 * k + 1) : ℕ) : ℝ) * a * u := by
          have hm_le : (((m + (2 * k + 1) : ℕ) : ℝ) * a) * u ≤ (m : ℝ) :=
            (le_div_iff₀' hden_pos).mp hu_le
          linarith only [hm_le]
        unfold coalescedFnDeriv
        simp only [Nat.add_sub_cancel]
        exact mul_nonneg (mul_nonneg (pow_nonneg hu0 _) (hsq_even u)) hlin
    linarith only [hftc, hnn]
  · have hI : IntervalIntegrable (fun u => -coalescedFnDeriv m (2 * k + 1) a u) volume x y := by
      unfold coalescedFnDeriv; exact (by fun_prop : Continuous _).intervalIntegrable x y
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hasDerivAt_coalescedFn hm hr a u).neg) hI
    have hnn : 0 ≤ ∫ u in x..y, -coalescedFnDeriv m (2 * k + 1) a u :=
      intervalIntegral.integral_nonneg hxy fun u hu => by
        have hu_ge : u_star ≤ u := hx.trans hu.1
        have hu0 : 0 ≤ u := hustar_nn.trans hu_ge
        have hlin : 0 ≤ ((m + (2 * k + 1) : ℕ) : ℝ) * a * u - (m : ℝ) := by
          have hm_ge : (m : ℝ) ≤ (((m + (2 * k + 1) : ℕ) : ℝ) * a) * u :=
            (div_le_iff₀' hden_pos).mp hu_ge
          linarith only [hm_ge]
        have heq : -coalescedFnDeriv m (2 * k + 1) a u =
            u ^ (m - 1) * (1 - a * u) ^ (2 * k) *
              (((m + (2 * k + 1) : ℕ) : ℝ) * a * u - (m : ℝ)) := by
          unfold coalescedFnDeriv; simp only [Nat.add_sub_cancel]; ring
        rw [heq]
        exact mul_nonneg (mul_nonneg (pow_nonneg hu0 _) (hsq_even u)) hlin
    simp only [Pi.neg_apply] at hftc
    linarith only [hftc, hnn]

/-- Odd-harmonic polynomial shift summand `(Q(log(2k + 2)) - Q(log(2k + 1))) · (2k + 1)^{-s}`
expressed directly in terms of the shifted Taylor polynomial `Q`. -/
def coreShiftedOddTerm (Q : Polynomial ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  ((Q.eval (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
      Q.eval (Real.log ((2 * k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
    (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s)

/-- Convergent odd-harmonic shift series `∑'_{k=0}^∞ coreShiftedOddTerm Q s k`. -/
def coreShiftedOddSeries (Q : Polynomial ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, coreShiftedOddTerm Q s k

/-! ### Part 4: Elementary Rational Logarithm and Fractional-Power Brackets (`2..13`) -/

private theorem log_one_add_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧
    Real.log (1 + x) ≤ x ∧
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) ∧
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 ∧
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
  have hI_inv : IntervalIntegrable (fun u : ℝ => 1 / (1 + u)) volume 0 x := by
    refine (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) ?_).intervalIntegrable_of_Icc hx0
    intro u hu; dsimp only [Pi.add_apply, id]; linarith only [hu.1]
  have hd_log : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
    intro u hu; rw [Set.uIcc_of_le hx0] at hu
    have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (((hasDerivAt_id' u).const_add (1 : ℝ)).log h1u.ne').congr_deriv (by field_simp [h1u.ne'])
  have hv_log := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hI_inv
  rw [add_zero, Real.log_one, sub_zero] at hv_log
  have poly_int : ∀ (P P' : ℝ → ℝ), Continuous P' →
      (∀ u : ℝ, HasDerivAt P (P' u) u) → P 0 = 0 →
      ((∀ u ∈ Set.Icc 0 x, P' u ≤ 1 / (1 + u)) → P x ≤ Real.log (1 + x)) ∧
      ((∀ u ∈ Set.Icc 0 x, 1 / (1 + u) ≤ P' u) → Real.log (1 + x) ≤ P x) := by
    intro P P' hcont hderiv hP0
    have hI_P : IntervalIntegrable P' volume 0 x := hcont.intervalIntegrable 0 x
    have hv_P := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hI_P
    rw [hP0, sub_zero] at hv_P
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · rw [← hv_log, ← hv_P]; exact intervalIntegral.integral_mono_on hx0 hI_P hI_inv hle
    · rw [← hv_log, ← hv_P]; exact intervalIntegral.integral_mono_on hx0 hI_inv hI_P hge
  have hb2 := poly_int (fun t => t - t ^ 2 / 2) (fun t => 1 - t) (by fun_prop)
    (fun u => (((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2))).congr_deriv (by ring))
    (by ring)
  have hb1 := poly_int (fun t => t) (fun _ => 1) (by fun_prop) (fun u => hasDerivAt_id' u) rfl
  have hb4 := poly_int (fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
    (fun t => 1 - t + t ^ 2 - t ^ 3) (by fun_prop)
    (fun u => (((((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
      (((hasDerivAt_id' u).pow 3).div_const 3)).sub
      (((hasDerivAt_id' u).pow 4).div_const 4))).congr_deriv (by ring))
    (by ring)
  have hb3 := poly_int (fun t => t - t ^ 2 / 2 + t ^ 3 / 3)
    (fun t => 1 - t + t ^ 2) (by fun_prop)
    (fun u => ((((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
      (((hasDerivAt_id' u).pow 3).div_const 3))).congr_deriv (by ring))
    (by ring)
  have hb5 := poly_int (fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5)
    (fun t => 1 - t + t ^ 2 - t ^ 3 + t ^ 4) (by fun_prop)
    (fun u => ((((((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
      (((hasDerivAt_id' u).pow 3).div_const 3)).sub
      (((hasDerivAt_id' u).pow 4).div_const 4)).add
      (((hasDerivAt_id' u).pow 5).div_const 5))).congr_deriv (by ring))
    (by ring)
  refine ⟨hb2.1 fun u hu => ?_, hb1.2 fun u hu => ?_, hb4.1 fun u hu => ?_,
    hb3.2 fun u hu => ?_, hb5.2 fun u hu => ?_⟩
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (le_div_iff₀ h1u).mpr (by nlinarith only [sq_nonneg u])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (div_le_iff₀ h1u).mpr (by linarith only [hu.1])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (le_div_iff₀ h1u).mpr (by nlinarith only [sq_nonneg (u ^ 2)])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (div_le_iff₀ h1u).mpr (by nlinarith only [hu.1, sq_nonneg u])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    have hu4 : 0 ≤ u ^ 5 := pow_nonneg hu.1 5
    exact (div_le_iff₀ h1u).mpr (by linarith only [hu4,
      show (1 - u + u ^ 2 - u ^ 3 + u ^ 4) * (1 + u) = 1 + u ^ 5 by ring])

private theorem log_brackets_two_to_thirteen :
    (69314 / 100000 : ℝ) < Real.log 2 ∧ Real.log 2 < (69315 / 100000 : ℝ) ∧
    (10941 / 10000 : ℝ) < Real.log 3 ∧ Real.log 3 < (11005 / 10000 : ℝ) ∧
    (138628 / 100000 : ℝ) < Real.log 4 ∧ Real.log 4 < (138630 / 100000 : ℝ) ∧
    (16050 / 10000 : ℝ) < Real.log 5 ∧ Real.log 5 < (16103 / 10000 : ℝ) ∧
    (178724 / 100000 : ℝ) < Real.log 6 ∧ Real.log 6 < (179365 / 100000 : ℝ) ∧
    (19365 / 10000 : ℝ) < Real.log 7 ∧ Real.log 7 < (19468 / 10000 : ℝ) ∧
    (207942 / 100000 : ℝ) < Real.log 8 ∧ Real.log 8 < (207945 / 100000 : ℝ) ∧
    (10941 / 5000 : ℝ) < Real.log 9 ∧ Real.log 9 < (2201 / 1000 : ℝ) ∧
    (229814 / 100000 : ℝ) < Real.log 10 ∧ Real.log 10 < (230345 / 100000 : ℝ) ∧
    (119657 / 50000 : ℝ) < Real.log 11 ∧ Real.log 11 < (48069 / 20000 : ℝ) ∧
    (124019 / 50000 : ℝ) < Real.log 12 ∧ Real.log 12 < (6217 / 2500 : ℝ) ∧
    (5 / 2 : ℝ) < Real.log 13 ∧ Real.log 13 < (5 / 2 + 2 / 25 : ℝ) := by
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have ht_half := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have ht_qtr := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have ht_sev := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 7)
  have ht_ten := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have ht_twv := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12)
  have hlg4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
  have hlg3 : Real.log 3 = Real.log 2 + Real.log (1 + 1 / 2) := by
    rw [← Real.log_mul two_ne_zero (by norm_num)]; norm_num
  have hlg5 : Real.log 5 = 2 * Real.log 2 + Real.log (1 + 1 / 4) := by
    rw [← hlg4, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlg6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have hlg8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.log_mul two_ne_zero (by norm_num), hlg4]; ring
  have hlg7 : Real.log 7 = 3 * Real.log 2 - Real.log (1 + 1 / 7) := by
    have h87 : Real.log 8 = Real.log 7 + Real.log (1 + 1 / 7) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith only [hlg8, h87]
  have hlg9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  have hlg10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have hlg11 : Real.log 11 = Real.log 10 + Real.log (1 + 1 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlg12 : Real.log 12 = Real.log 3 + Real.log 4 := by
    rw [show (12 : ℝ) = 3 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlg13 : Real.log 13 = Real.log 12 + Real.log (1 + 1 / 12) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  refine ⟨by linarith only [h2_lo], by linarith only [h2_hi],
    by linarith only [hlg3, h2_lo, ht_half.2.2.1],
    by linarith only [hlg3, h2_hi, ht_half.2.2.2.2],
    by linarith only [hlg4, h2_lo], by linarith only [hlg4, h2_hi],
    by linarith only [hlg5, h2_lo, ht_qtr.1],
    by linarith only [hlg5, h2_hi, ht_qtr.2.2.2.1],
    by linarith only [hlg6, hlg3, h2_lo, ht_half.2.2.1],
    by linarith only [hlg6, hlg3, h2_hi, ht_half.2.2.2.2],
    by linarith only [hlg7, h2_lo, ht_sev.2.1],
    by linarith only [hlg7, h2_hi, ht_sev.1],
    by linarith only [hlg8, h2_lo], by linarith only [hlg8, h2_hi],
    by linarith only [hlg9, hlg3, h2_lo, ht_half.2.2.1],
    by linarith only [hlg9, hlg3, h2_hi, ht_half.2.2.2.2],
    by linarith only [hlg10, hlg5, h2_lo, ht_qtr.1],
    by linarith only [hlg10, hlg5, h2_hi, ht_qtr.2.2.2.1],
    by linarith only [hlg11, hlg10, hlg5, h2_lo, ht_qtr.1, ht_ten.1],
    by linarith only [hlg11, hlg10, hlg5, h2_hi, ht_qtr.2.2.2.1, ht_ten.2.1],
    by linarith only [hlg12, hlg3, hlg4, h2_lo, ht_half.2.2.1],
    by linarith only [hlg12, hlg3, hlg4, h2_hi, ht_half.2.2.2.2],
    by linarith only [hlg13, hlg12, hlg3, hlg4, h2_lo, ht_half.2.2.1, ht_twv.1],
    by linarith only [hlg13, hlg12, hlg3, hlg4, h2_hi, ht_half.2.2.2.2, ht_twv.2.1]⟩

private theorem rpow_neg_half_bounds :
    (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 578 / 1000 ∧
    (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 448 / 1000 ∧
    (7 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 378 / 1000 ∧
    (9 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 3 ∧
    (11 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 302 / 1000 ∧
    ((14 / 13 : ℝ) ^ (1 / 2 : ℝ)) * ((13 : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 288 / 1000 := by
  have pow2_cmp : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a ^ 2 ≤ b ^ 2 ↔ a ≤ b) := fun {a b} ha hb => by
    constructor
    · intro h; by_contra hgt; exact not_lt_of_ge h (pow_lt_pow_left₀ (not_le.mp hgt) hb (by decide))
    · intro h; exact pow_le_pow_left₀ ha h 2
  have hrp2 : ∀ (x : ℝ), 0 < x → (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
    intro x hx
    rw [← Real.rpow_natCast (x ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hx.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow2_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp2 3 (by norm_num)]; norm_num
  · rw [← pow2_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp2 5 (by norm_num)]; norm_num
  · rw [← pow2_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp2 7 (by norm_num)]; norm_num
  · rw [← pow2_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp2 9 (by norm_num)]; norm_num
  · rw [← pow2_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp2 11 (by norm_num)]; norm_num
  · rw [← pow2_cmp (by positivity) (by norm_num), mul_pow,
      ← Real.rpow_natCast ((14 / 13 : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 14 / 13),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
      hrp2 13 (by norm_num)]
    norm_num

private theorem rpow_neg_three_quarters_bounds_cubic :
    (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 439 / 1000 ∧
    (5 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 10 ∧
    (7 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 233 / 1000 ∧
    ((10 / 9 : ℝ) ^ (3 / 4 : ℝ)) * ((9 : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 21 / 100 := by
  have pow4_cmp : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a ^ 4 ≤ b ^ 4 ↔ a ≤ b) := fun {a b} ha hb => by
    constructor
    · intro h; by_contra hgt; exact not_lt_of_ge h (pow_lt_pow_left₀ (not_le.mp hgt) hb (by decide))
    · intro h; exact pow_le_pow_left₀ ha h 4
  have hrp4 : ∀ (x : ℝ), 0 < x → (x ^ (-(3 / 4 : ℝ))) ^ 4 = x⁻¹ ^ 3 := by
    intro x hx
    rw [← Real.rpow_natCast (x ^ (-(3 / 4 : ℝ))) 4, ← Real.rpow_mul hx.le,
      show -(3 / 4 : ℝ) * (4 : ℕ) = -(3 : ℕ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_natCast, inv_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← pow4_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp4 3 (by norm_num)]; norm_num
  · rw [← pow4_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp4 5 (by norm_num)]; norm_num
  · rw [← pow4_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp4 7 (by norm_num)]; norm_num
  · rw [← pow4_cmp (by positivity) (by norm_num), mul_pow,
      ← Real.rpow_natCast ((10 / 9 : ℝ) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10 / 9),
      show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      hrp4 9 (by norm_num)]
    norm_num

/-! ### Part 5: Full Right-Half-Plane (`1 / 2 ≤ Re s`) Positivity for `P_{(2, 9)}` -/

private def g29Coeff : ℕ → ℝ
  | 0 => -(9397429 / 20000000 : ℝ)
  | 1 => -(9397429 / 40000000 : ℝ)
  | 2 => 150602571 / 160000000
  | 3 => -(165799143 / 320000000 : ℝ)
  | 4 => 352600857 / 2560000000
  | 5 => -(554599143 / 25600000000 : ℝ)
  | 6 => 223373619 / 102400000000
  | 7 => -(29325483 / 204800000000 : ℝ)
  | 8 => 19663317 / 3276800000000
  | 9 => -(964467 / 6553600000000 : ℝ)
  | 10 => 216513 / 131072000000000
  | _ => 0

private theorem g29_ode (u : ℝ) :
    (1 / 2 : ℝ) * polySum 10 g29Coeff u - polySumDeriv 10 g29Coeff u =
      -coalescedFnDeriv 2 9 (3 / 40) u := by
  simp only [polySum, polySumDeriv, Finset.sum_range_succ, Finset.sum_range_zero,
    g29Coeff, coalescedFnDeriv]
  norm_num
  ring

private theorem g29_ub_at_log13 {u : ℝ} (hu_lo : 5 / 2 ≤ u) (hu_hi : u ≤ 5 / 2 + 2 / 25) :
    polySum 10 g29Coeff u ≤ 4641 / 10000 := by
  set t : ℝ := u - 5 / 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hu_lo]
  have ht_hi : t ≤ 2 / 25 := by dsimp only [t]; linarith only [hu_hi]
  have hu_eq : u = 5 / 2 + t := by dsimp only [t]; ring
  have hshift : polySum 10 g29Coeff u =
      (2407615953306921 / 5368709120000000 : ℝ) +
      (261121392552037 / 1342177280000000 : ℝ) * t -
      (190861059147147 / 1342177280000000 : ℝ) * t ^ 2 +
      (1766310616143 / 83886080000000 : ℝ) * t ^ 3 +
      (1310925404817 / 167772160000000 : ℝ) * t ^ 4 -
      (664816120101 / 209715200000000 : ℝ) * t ^ 5 +
      (114519785877 / 209715200000000 : ℝ) * t ^ 6 -
      (1394359029 / 26214400000000 : ℝ) * t ^ 7 +
      (330733449 / 104857600000000 : ℝ) * t ^ 8 -
      (2775303 / 26214400000000 : ℝ) * t ^ 9 +
      (216513 / 131072000000000 : ℝ) * t ^ 10 := by
    rw [hu_eq]
    simp only [polySum, Finset.sum_range_succ, Finset.sum_range_zero, g29Coeff]
    ring
  have hp1 : t ≤ (2 / 25 : ℝ) := ht_hi
  have hp3 : t ^ 3 ≤ (2 / 25 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 ht_hi 3
  have hp4 : t ^ 4 ≤ (2 / 25 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht_hi 4
  have hp6 : t ^ 6 ≤ (2 / 25 : ℝ) ^ 6 := pow_le_pow_left₀ ht0 ht_hi 6
  have hp8 : t ^ 8 ≤ (2 / 25 : ℝ) ^ 8 := pow_le_pow_left₀ ht0 ht_hi 8
  have hp10 : t ^ 10 ≤ (2 / 25 : ℝ) ^ 10 := pow_le_pow_left₀ ht0 ht_hi 10
  have hn2 : 0 ≤ t ^ 2 := pow_nonneg ht0 2
  have hn5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
  have hn7 : 0 ≤ t ^ 7 := pow_nonneg ht0 7
  have hn9 : 0 ≤ t ^ 9 := pow_nonneg ht0 9
  rw [hshift]
  linarith only [hp1, hp3, hp4, hp6, hp8, hp10, hn2, hn5, hn7, hn9]

/-- **Height-Uniform Positivity `(coreShiftedOddSeries Q_{(2, 9)} s).re > 1 / 36` Across All
`1 / 2 ≤ Re s` (`re_coreShiftedOddSeries_criticalLineCoalesced_gt_one_div_36`):**
for every `s : ℂ` with `1 / 2 ≤ s.re` (including the critical line `s.re = 1 / 2`) and every
`s.im ∈ ℝ`, `coreShiftedOddTerm criticalLineCoalescedShiftedPoly s` is norm-summable and
`(1 / 36 : ℝ) < (coreShiftedOddSeries criticalLineCoalescedShiftedPoly s).re`. -/
theorem re_coreShiftedOddSeries_criticalLineCoalesced_gt_one_div_36
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    Summable (fun k : ℕ => ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s k‖) ∧
      (1 / 36 : ℝ) < (coreShiftedOddSeries criticalLineCoalescedShiftedPoly s).re := by
  obtain ⟨h2_lo, h2_hi, h3_lo, _, _, h4_hi, h5_lo, _, _, h6_hi, h7_lo, _, _, h8_hi,
    h9_lo, _, _, h10_hi, h11_lo, h11_hi, h12_lo, h12_hi, h13_lo, h13_hi⟩ :=
    log_brackets_two_to_thirteen
  obtain ⟨hc3_hi, hc5_hi, hc7_hi, hc9_hi, hc11_hi, hc13_hi⟩ := rpow_neg_half_bounds
  let Qfn : ℝ → ℝ := coalescedFn 2 9 (3 / 40)
  have hma := coalescedFn_odd_monotone_and_antitone (m := 2) (k := 4) (by omega)
    (by norm_num : (0 : ℝ) < 3 / 40)
  have hustar_eq : ((2 : ℕ) : ℝ) / (((2 + (2 * 4 + 1) : ℕ) : ℝ) * (3 / 40)) = 80 / 33 := by
    norm_num
  have hQ_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 80 / 33 → Qfn a ≤ Qfn b := by
    intro a b ha hab hb; exact hma.1 ha hab (by rwa [hustar_eq])
  have hQ_anti : ∀ {a b : ℝ}, 80 / 33 ≤ a → a ≤ b → Qfn b ≤ Qfn a := by
    intro a b ha hab; exact hma.2 (by rwa [hustar_eq]) hab
  have hterm_eq : ∀ k : ℕ,
      coreShiftedOddTerm criticalLineCoalescedShiftedPoly s k =
        ((Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
            Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    intro k
    unfold coreShiftedOddTerm criticalLineCoalescedShiftedPoly
    rw [coalescedShiftedPoly_eval_eq, coalescedShiftedPoly_eval_eq]
  have hterm_norm : ∀ k : ℕ,
      ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s k‖ =
        |Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
            Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ))| *
          ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro k
    have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    rw [hterm_eq k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  have hterm0 :
      coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 0 = (Qfn (Real.log 2) : ℂ) := by
    rw [hterm_eq 0]
    have hq0 : Qfn 0 = 0 := by dsimp only [Qfn, coalescedFn]; ring
    norm_num [hq0, Complex.one_cpow]
  have hlead_lo : Qfn (69314 / 100000) ≤ Qfn (Real.log 2) :=
    hQ_mono (by norm_num) h2_lo.le (by linarith only [h2_hi])
  have hfin_step : ∀ {k : ℕ} {l_odd u_ev c_rp : ℝ},
      0 ≤ l_odd → l_odd ≤ Real.log ((2 * k + 1 : ℕ) : ℝ) →
      Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ u_ev → u_ev ≤ 80 / 33 →
      ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ c_rp →
      ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s k‖ ≤
        (Qfn u_ev - Qfn l_odd) * c_rp := by
    intro k l_odd u_ev c_rp hl0 hl_le hu_le hu_top hrp_c
    rw [hterm_norm k]
    have hlg_le : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ Real.log ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))
    have hq12 : Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ)) ≤ Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) :=
      hQ_mono (hl0.trans hl_le) hlg_le (hu_le.trans hu_top)
    have hq_hi : Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) ≤ Qfn u_ev :=
      hQ_mono ((hl0.trans hl_le).trans hlg_le) hu_le hu_top
    have hq_lo : Qfn l_odd ≤ Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ)) :=
      hQ_mono hl0 hl_le ((hlg_le.trans hu_le).trans hu_top)
    have hrp : ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re) ≤ c_rp :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
        (by linarith only [hs])).trans hrp_c
    rw [abs_of_nonneg (sub_nonneg.mpr hq12)]
    exact mul_le_mul (by linarith only [hq_hi, hq_lo]) hrp
      (Real.rpow_nonneg (by positivity) _) (by linarith only [hq_lo, hq12, hq_hi])
  have hk1_ub : ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 1‖ ≤
      (Qfn (138630 / 100000) - Qfn (10941 / 10000)) * (578 / 1000) :=
    hfin_step (by norm_num) (by norm_num; linarith only [h3_lo])
      (by norm_num; linarith only [h4_hi]) (by norm_num)
      (by rw [show ((2 * 1 + 1 : ℕ) : ℝ) = 3 by norm_num]; exact hc3_hi)
  have hk2_ub : ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 2‖ ≤
      (Qfn (179365 / 100000) - Qfn (16050 / 10000)) * (448 / 1000) :=
    hfin_step (by norm_num) (by norm_num; linarith only [h5_lo])
      (by norm_num; linarith only [h6_hi]) (by norm_num)
      (by rw [show ((2 * 2 + 1 : ℕ) : ℝ) = 5 by norm_num]; exact hc5_hi)
  have hk3_ub : ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 3‖ ≤
      (Qfn (207945 / 100000) - Qfn (19365 / 10000)) * (378 / 1000) :=
    hfin_step (by norm_num) (by norm_num; linarith only [h7_lo])
      (by norm_num; linarith only [h8_hi]) (by norm_num)
      (by rw [show ((2 * 3 + 1 : ℕ) : ℝ) = 7 by norm_num]; exact hc7_hi)
  have hk4_ub : ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 4‖ ≤
      (Qfn (230345 / 100000) - Qfn (10941 / 5000)) * (1 / 3) :=
    hfin_step (by norm_num) (by norm_num; linarith only [h9_lo])
      (by norm_num; linarith only [h10_hi]) (by norm_num)
      (by rw [show ((2 * 4 + 1 : ℕ) : ℝ) = 9 by norm_num]; exact hc9_hi)
  -- `k = 5` (`[log 11, log 12]` straddles `80 / 33`):
  have hk5_ub : ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 5‖ ≤
      (Qfn (80 / 33) - Qfn (6217 / 2500)) * (302 / 1000) := by
    rw [hterm_norm 5]
    have h11 : ((2 * 5 + 1 : ℕ) : ℝ) = 11 := by norm_num
    have h12 : ((2 * 5 + 2 : ℕ) : ℝ) = 12 := by norm_num
    rw [h11, h12]
    have hq11_hi : Qfn (Real.log 11) ≤ Qfn (80 / 33) :=
      hQ_mono (by linarith only [h11_lo]) (by linarith only [h11_hi]) le_rfl
    have hq11_lo : Qfn (119657 / 50000) ≤ Qfn (Real.log 11) :=
      hQ_mono (by norm_num) h11_lo.le (by linarith only [h11_hi])
    have hq12_hi : Qfn (Real.log 12) ≤ Qfn (80 / 33) :=
      hQ_anti le_rfl (by linarith only [h12_lo])
    have hq12_lo : Qfn (6217 / 2500) ≤ Qfn (Real.log 12) :=
      hQ_anti (by linarith only [h12_lo]) h12_hi.le
    have hcmp_12_11 : Qfn (6217 / 2500) ≤ Qfn (119657 / 50000) := by
      dsimp only [Qfn, coalescedFn]; norm_num
    have habs_diff : |Qfn (Real.log 12) - Qfn (Real.log 11)| ≤
        Qfn (80 / 33) - Qfn (6217 / 2500) :=
      abs_le.mpr ⟨by linarith only [hq12_lo, hq11_hi],
        by linarith only [hq12_hi, hq11_lo, hcmp_12_11]⟩
    have hrp11 : (11 : ℝ) ^ (-s.re) ≤ 302 / 1000 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])).trans hc11_hi
    exact mul_le_mul habs_diff hrp11 (Real.rpow_nonneg (by norm_num) _)
      (by linarith only [hq12_lo, hq12_hi])
  -- `k ≥ 6` (`k = m + 6`, `2m + 13 ≥ 13`) via `antitone_and_nonneg_polySum_mul_exp`:
  have hqd_nn : ∀ {u : ℝ}, 80 / 33 ≤ u → 0 ≤ -coalescedFnDeriv 2 9 (3 / 40) u := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith only [hu]
    have hsq : 0 ≤ (1 - (3 / 40 : ℝ) * u) ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]
      exact pow_nonneg (sq_nonneg _) 4
    have heq : -coalescedFnDeriv 2 9 (3 / 40) u =
        u * (1 - (3 / 40 : ℝ) * u) ^ 8 * ((33 / 40 : ℝ) * u - 2) := by
      unfold coalescedFnDeriv; norm_num; ring
    rw [heq]
    exact mul_nonneg (mul_nonneg hu0 hsq) (by linarith only [hu])
  have hG_lap := antitone_and_nonneg_polySum_mul_exp 10 g29Coeff
    (σ₀ := 1 / 2) (u_star := 80 / 33) (by norm_num)
    (by unfold coalescedFnDeriv; fun_prop) g29_ode hqd_nn
  let F : ℕ → ℝ := fun m =>
    polySum 10 g29Coeff (Real.log ((2 * m + 13 : ℕ) : ℝ)) *
      Real.exp (-(1 / 2 : ℝ) * Real.log ((2 * m + 13 : ℕ) : ℝ))
  have hF_nn : ∀ m : ℕ, 0 ≤ F m := by
    intro m
    have ha_ge : 80 / 33 ≤ Real.log ((2 * m + 13 : ℕ) : ℝ) :=
      (by linarith only [h13_lo] : (80 / 33 : ℝ) ≤ Real.log 13).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 13 ≤ 2 * m + 13)))
    exact (hG_lap.2.2 ha_ge).1
  have hk6_step : ∀ m : ℕ,
      ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 6)‖ ≤
        (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * (F m - F (m + 1)) := by
    intro m
    have hidx1 : 2 * (m + 6) + 1 = 2 * m + 13 := by omega
    have hidx2 : 2 * (m + 6) + 2 = 2 * m + 14 := by omega
    have hidx3 : 2 * (m + 1) + 13 = 2 * m + 15 := by omega
    rw [hterm_norm (m + 6), hidx1, hidx2]
    set a : ℝ := Real.log ((2 * m + 13 : ℕ) : ℝ)
    set b : ℝ := Real.log ((2 * m + 14 : ℕ) : ℝ)
    set c : ℝ := Real.log ((2 * m + 15 : ℕ) : ℝ)
    have ha_ge : 80 / 33 ≤ a :=
      (by linarith only [h13_lo] : (80 / 33 : ℝ) ≤ Real.log 13).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 13 ≤ 2 * m + 13)))
    have hab : a ≤ b :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * m + 13 ≤ 2 * m + 14))
    have hbc : b ≤ c :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * m + 14 ≤ 2 * m + 15))
    have hq_anti : Qfn b ≤ Qfn a := hQ_anti ha_ge hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq_anti)]
    have hrp_s : ((2 * m + 13 : ℕ) : ℝ) ^ (-s.re) ≤ ((2 * m + 13 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * m + 13))
        (by linarith only [hs])
    have hrat_1413 : ((2 * m + 14 : ℕ) : ℝ) ≤ (14 / 13 : ℝ) * ((2 * m + 13 : ℕ) : ℝ) := by
      have hnat : (13 : ℝ) * ((2 * m + 14 : ℕ) : ℝ) ≤ 14 * ((2 * m + 13 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 13 * (2 * m + 14) ≤ 14 * (2 * m + 13))
      linarith only [hnat]
    have hrp_prod : (14 / 13 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 * m + 13 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ((2 * m + 14 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hrat_1413 (by norm_num)
    have hcancel_1413 :
        (14 / 13 : ℝ) ^ (1 / 2 : ℝ) *
            ((14 / 13 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 * m + 13 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
          ((2 * m + 13 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 14 / 13),
        show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
    have hexp_b : ((2 * m + 14 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ) * b) := by
      dsimp only [b]; rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have hrp_ub : ((2 * m + 13 : ℕ) : ℝ) ^ (-s.re) ≤
        (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * b) := by
      calc ((2 * m + 13 : ℕ) : ℝ) ^ (-s.re)
          ≤ ((2 * m + 13 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := hrp_s
        _ = (14 / 13 : ℝ) ^ (1 / 2 : ℝ) *
              ((14 / 13 : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 * m + 13 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
            hcancel_1413.symm
        _ ≤ (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * ((2 * m + 14 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp_prod (by positivity)
        _ = (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * b) := by rw [hexp_b]
    let φ : ℝ → ℝ := fun u => (-coalescedFnDeriv 2 9 (3 / 40) u) * Real.exp (-(1 / 2 : ℝ) * u)
    have hφ_cont : Continuous φ := by unfold φ coalescedFnDeriv; fun_prop
    have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := b) (f := fun u => -Qfn u)
      (f' := fun u => -coalescedFnDeriv 2 9 (3 / 40) u)
      (fun u _ => (hasDerivAt_coalescedFn (by omega) (by omega) (3 / 40) u).neg)
      ((by unfold coalescedFnDeriv; fun_prop : Continuous _).intervalIntegrable a b)
    have hq_int : (Qfn a - Qfn b) * Real.exp (-(1 / 2 : ℝ) * b) ≤ ∫ u in a..b, φ u := by
      have heq : (Qfn a - Qfn b) * Real.exp (-(1 / 2 : ℝ) * b) =
          ∫ u in a..b, (-coalescedFnDeriv 2 9 (3 / 40) u) * Real.exp (-(1 / 2 : ℝ) * b) := by
        rw [intervalIntegral.integral_mul_const, hftc_q]; ring
      rw [heq]
      refine intervalIntegral.integral_mono_on hab
        ((by unfold coalescedFnDeriv; fun_prop : Continuous _).intervalIntegrable a b)
        (hφ_cont.intervalIntegrable a b) fun u hu => ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hu.2])) (hqd_nn (ha_ge.trans hu.1))
    have hbc_nn : 0 ≤ ∫ u in b..c, φ u :=
      intervalIntegral.integral_nonneg hbc fun u hu =>
        mul_nonneg (hqd_nn (ha_ge.trans (hab.trans hu.1))) (Real.exp_pos _).le
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) a b)
      (hφ_cont.intervalIntegrable (μ := volume) b c)
    have hftc_G := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := c)
      (f := fun x => -polySum 10 g29Coeff x * Real.exp (-(1 / 2 : ℝ) * x)) (f' := φ)
      (fun u _ => hG_lap.1 u) (hφ_cont.intervalIntegrable a c)
    have hac_eq : ∫ u in a..c, φ u = F m - F (m + 1) := by
      rw [hftc_G]; dsimp only [F, a, c]; rw [hidx3]; ring
    have hint_le : (Qfn a - Qfn b) * Real.exp (-(1 / 2 : ℝ) * b) ≤ F m - F (m + 1) := by
      linarith only [hq_int, hbc_nn, hadj, hac_eq]
    calc (Qfn a - Qfn b) * ((2 * m + 13 : ℕ) : ℝ) ^ (-s.re)
        ≤ (Qfn a - Qfn b) * ((14 / 13 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left hrp_ub (sub_nonneg.mpr hq_anti)
      _ = (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * ((Qfn a - Qfn b) * Real.exp (-(1 / 2 : ℝ) * b)) := by ring
      _ ≤ (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * (F m - F (m + 1)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hk6_tel : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 6)‖ ≤
        (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * (F 0 - F M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hst := hk6_step M
      linarith only [ih, hst]
  have hF0_ub : (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * F 0 ≤ (288 / 1000) * (4641 / 10000) := by
    have hF0_eq : F 0 = polySum 10 g29Coeff (Real.log 13) * (13 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [F]
      have h13_eq : ((2 * 0 + 13 : ℕ) : ℝ) = 13 := by norm_num
      rw [h13_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 13)]
      congr 2; ring
    have hg13_nn : 0 ≤ polySum 10 g29Coeff (Real.log 13) :=
      (hG_lap.2.2 (by linarith only [h13_lo])).2
    have hg13_ub : polySum 10 g29Coeff (Real.log 13) ≤ 4641 / 10000 :=
      g29_ub_at_log13 h13_lo.le h13_hi.le
    rw [hF0_eq]
    calc (14 / 13 : ℝ) ^ (1 / 2 : ℝ) *
            (polySum 10 g29Coeff (Real.log 13) * (13 : ℝ) ^ (-(1 / 2 : ℝ)))
        = (((14 / 13 : ℝ) ^ (1 / 2 : ℝ)) * ((13 : ℝ) ^ (-(1 / 2 : ℝ)))) *
            polySum 10 g29Coeff (Real.log 13) := by ring
      _ ≤ (288 / 1000) * (4641 / 10000) := mul_le_mul hc13_hi hg13_ub hg13_nn (by norm_num)
  have hk6_partial : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 6)‖ ≤
        (288 / 1000) * (4641 / 10000) := by
    intro M
    have hnnM : 0 ≤ (14 / 13 : ℝ) ^ (1 / 2 : ℝ) * F M := mul_nonneg (by positivity) (hF_nn M)
    linarith only [hk6_tel M, hnnM, hF0_ub]
  have hsum6 : Summable (fun m : ℕ =>
      ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 6)‖) :=
    summable_of_sum_range_le (fun m => norm_nonneg _) hk6_partial
  have hk6_tsum : ∑' m : ℕ,
      ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 6)‖ ≤
        (288 / 1000) * (4641 / 10000) :=
    le_of_tendsto' hsum6.hasSum.tendsto_sum_nat hk6_partial
  have hsum_norm : Summable (fun k : ℕ =>
      ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s k‖) :=
    (summable_nat_add_iff 6).mp hsum6
  refine ⟨hsum_norm, ?_⟩
  have hsum : Summable (coreShiftedOddTerm criticalLineCoalescedShiftedPoly s) := hsum_norm.of_norm
  have hsum_norm1 : Summable (fun m : ℕ =>
      ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)‖) :=
    (summable_nat_add_iff 1).mpr hsum_norm
  have hsplit_head : coreShiftedOddSeries criticalLineCoalescedShiftedPoly s =
      (Qfn (Real.log 2) : ℂ) +
        ∑' m : ℕ, coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1) := by
    unfold coreShiftedOddSeries
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm0]
  have htail_norm :
      ‖∑' m : ℕ, coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)‖ ≤
        (Qfn (138630 / 100000) - Qfn (10941 / 10000)) * (578 / 1000) +
        (Qfn (179365 / 100000) - Qfn (16050 / 10000)) * (448 / 1000) +
        (Qfn (207945 / 100000) - Qfn (19365 / 10000)) * (378 / 1000) +
        (Qfn (230345 / 100000) - Qfn (10941 / 5000)) * (1 / 3) +
        (Qfn (80 / 33) - Qfn (6217 / 2500)) * (302 / 1000) +
        (288 / 1000) * (4641 / 10000) := by
    have htn := norm_tsum_le_tsum_norm hsum_norm1
    have hsp5 : (∑' m : ℕ, ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)‖) =
        (∑ m ∈ Finset.range 5, ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)‖) +
          ∑' m : ℕ, ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 6)‖ := by
      simpa only [Nat.add_assoc] using (hsum_norm1.sum_add_tsum_nat_add 5).symm
    have hsp15 : (∑ m ∈ Finset.range 5,
          ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)‖) =
        ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 1‖ +
        ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 2‖ +
        ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 3‖ +
        ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 4‖ +
        ‖coreShiftedOddTerm criticalLineCoalescedShiftedPoly s 5‖ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith only [htn, hsp5, hsp15, hk1_ub, hk2_ub, hk3_ub, hk4_ub, hk5_ub, hk6_tsum]
  have hre_tail :
      -‖∑' m : ℕ, coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)‖ ≤
        (∑' m : ℕ, coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have hnum_margin : (1 / 36 : ℝ) <
      Qfn (69314 / 100000) -
        ((Qfn (138630 / 100000) - Qfn (10941 / 10000)) * (578 / 1000) +
          (Qfn (179365 / 100000) - Qfn (16050 / 10000)) * (448 / 1000) +
          (Qfn (207945 / 100000) - Qfn (19365 / 10000)) * (378 / 1000) +
          (Qfn (230345 / 100000) - Qfn (10941 / 5000)) * (1 / 3) +
          (Qfn (80 / 33) - Qfn (6217 / 2500)) * (302 / 1000) +
          (288 / 1000) * (4641 / 10000)) := by
    dsimp only [Qfn, coalescedFn]
    norm_num
  have hre_eq : (coreShiftedOddSeries criticalLineCoalescedShiftedPoly s).re =
      Qfn (Real.log 2) +
        (∑' m : ℕ, coreShiftedOddTerm criticalLineCoalescedShiftedPoly s (m + 1)).re := by
    rw [hsplit_head, Complex.add_re, Complex.ofReal_re]
  linarith only [hre_eq, hlead_lo, hre_tail, htail_norm, hnum_margin]

/-! ### Part 6: Triple-Jet (`m = 3`) Positivity on `3 / 4 ≤ Re s` for `P_{(3, 17)}` -/

private def g317Coeff : ℕ → ℝ
  | 0 => -(88844224 / 439453125 : ℝ)
  | 1 => -(22211056 / 146484375 : ℝ)
  | 2 => -(2776382 / 48828125 : ℝ)
  | 3 => 96268059 / 97656250
  | 4 => -(1703383323 / 1562500000 : ℝ)
  | 5 => 18796100031 / 31250000000
  | 6 => -(52922649969 / 250000000000 : ℝ)
  | 7 => 52623551799 / 1000000000000
  | 8 => -(312030594603 / 32000000000000 : ℝ)
  | 9 => 177930551799 / 128000000000000
  | 10 => -(795357594603 / 5120000000000000 : ℝ)
  | 11 => 281515261131 / 20480000000000000
  | 12 => -(316601901369 / 327680000000000000 : ℝ)
  | 13 => 70486141761 / 1310720000000000000
  | 14 => -(24600935331 / 10485760000000000000 : ℝ)
  | 15 => 16506026019 / 209715200000000000000
  | 16 => -(26371696743 / 13421772800000000000000 : ℝ)
  | 17 => 1851009003 / 53687091200000000000000
  | 18 => -(817887699 / 2147483648000000000000000 : ℝ)
  | 19 => 43046721 / 21474836480000000000000000
  | _ => 0

private theorem g317_ode (u : ℝ) :
    (3 / 4 : ℝ) * polySum 19 g317Coeff u - polySumDeriv 19 g317Coeff u =
      -coalescedFnDeriv 3 17 (3 / 40) u := by
  simp only [polySum, polySumDeriv, Finset.sum_range_succ, Finset.sum_range_zero,
    g317Coeff, coalescedFnDeriv]
  norm_num
  ring

private theorem g317_ub_at_log9 {u : ℝ} (hu_lo : 2 ≤ u) (hu_hi : u ≤ 2 + 21 / 100) :
    polySum 19 g317Coeff u ≤ 263 / 1000 := by
  set t : ℝ := u - 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hu_lo]
  have ht_hi : t ≤ 21 / 100 := by dsimp only [t]; linarith only [hu_hi]
  have hu_eq : u = 2 + t := by dsimp only [t]; ring
  have hshift : polySum 19 g317Coeff u =
      (41766025689386414867 / 184320000000000000000 : ℝ) +
      (41766025689386414867 / 245760000000000000000 : ℝ) * t -
      (6513596871100886911 / 40960000000000000000 : ℝ) * t ^ 2 +
      (7009767618366936729 / 327680000000000000000 : ℝ) * t ^ 3 +
      (2404365750163564737 / 81920000000000000000 : ℝ) * t ^ 4 -
      (4298073977774142243 / 327680000000000000000 : ℝ) * t ^ 5 +
      (113936882089176531 / 81920000000000000000 : ℝ) * t ^ 6 +
      (964278906750092817 / 1310720000000000000000 : ℝ) * t ^ 7 -
      (986627894830822647 / 2621440000000000000000 : ℝ) * t ^ 8 +
      (988284797175137319 / 10485760000000000000000 : ℝ) * t ^ 9 -
      (83391205926544659 / 5242880000000000000000 : ℝ) * t ^ 10 +
      (82785282915062871 / 41943040000000000000000 : ℝ) * t ^ 11 -
      (3907529232771879 / 20971520000000000000000 : ℝ) * t ^ 12 +
      (1136775865278753 / 83886080000000000000000 : ℝ) * t ^ 13 -
      (3976145371179 / 5242880000000000000000 : ℝ) * t ^ 14 +
      (10813181665869 / 335544320000000000000000 : ℝ) * t ^ 15 -
      (1355797930293 / 1342177280000000000000000 : ℝ) * t ^ 16 +
      (118851996681 / 5368709120000000000000000 : ℝ) * t ^ 17 -
      (817887699 / 2684354560000000000000000 : ℝ) * t ^ 18 +
      (43046721 / 21474836480000000000000000 : ℝ) * t ^ 19 := by
    rw [hu_eq]
    simp only [polySum, Finset.sum_range_succ, Finset.sum_range_zero, g317Coeff]
    ring
  have hp1 : t ≤ (21 / 100 : ℝ) := ht_hi
  have hp3 : t ^ 3 ≤ (21 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 ht_hi 3
  have hp4 : t ^ 4 ≤ (21 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht_hi 4
  have hp6 : t ^ 6 ≤ (21 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ ht0 ht_hi 6
  have hp7 : t ^ 7 ≤ (21 / 100 : ℝ) ^ 7 := pow_le_pow_left₀ ht0 ht_hi 7
  have hp9 : t ^ 9 ≤ (21 / 100 : ℝ) ^ 9 := pow_le_pow_left₀ ht0 ht_hi 9
  have hp11 : t ^ 11 ≤ (21 / 100 : ℝ) ^ 11 := pow_le_pow_left₀ ht0 ht_hi 11
  have hp13 : t ^ 13 ≤ (21 / 100 : ℝ) ^ 13 := pow_le_pow_left₀ ht0 ht_hi 13
  have hp15 : t ^ 15 ≤ (21 / 100 : ℝ) ^ 15 := pow_le_pow_left₀ ht0 ht_hi 15
  have hp17 : t ^ 17 ≤ (21 / 100 : ℝ) ^ 17 := pow_le_pow_left₀ ht0 ht_hi 17
  have hp19 : t ^ 19 ≤ (21 / 100 : ℝ) ^ 19 := pow_le_pow_left₀ ht0 ht_hi 19
  have hn2 : 0 ≤ t ^ 2 := pow_nonneg ht0 2
  have hn5 : 0 ≤ t ^ 5 := pow_nonneg ht0 5
  have hn8 : 0 ≤ t ^ 8 := pow_nonneg ht0 8
  have hn10 : 0 ≤ t ^ 10 := pow_nonneg ht0 10
  have hn12 : 0 ≤ t ^ 12 := pow_nonneg ht0 12
  have hn14 : 0 ≤ t ^ 14 := pow_nonneg ht0 14
  have hn16 : 0 ≤ t ^ 16 := pow_nonneg ht0 16
  have hn18 : 0 ≤ t ^ 18 := pow_nonneg ht0 18
  rw [hshift]
  linarith only [hp1, hp3, hp4, hp6, hp7, hp9, hp11, hp13, hp15, hp17, hp19,
    hn2, hn5, hn8, hn10, hn12, hn14, hn16, hn18]

/-- **Height-Uniform Positivity `(coreShiftedOddSeries Q_{(3, 17)} s).re > 1 / 45` Across All
`3 / 4 ≤ Re s` (`re_coreShiftedOddSeries_cubicCoalesced_gt_one_div_45`):**
for every `s : ℂ` with `3 / 4 ≤ s.re` and every `s.im ∈ ℝ`,
`coreShiftedOddTerm cubicCoalescedShiftedPoly s` is norm-summable and
`(1 / 45 : ℝ) < (coreShiftedOddSeries cubicCoalescedShiftedPoly s).re`. -/
theorem re_coreShiftedOddSeries_cubicCoalesced_gt_one_div_45
    {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    Summable (fun k : ℕ => ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s k‖) ∧
      (1 / 45 : ℝ) < (coreShiftedOddSeries cubicCoalescedShiftedPoly s).re := by
  obtain ⟨h2_lo, h2_hi, h3_lo, _, _, h4_hi, h5_lo, _, _, h6_hi, h7_lo, h7_hi, h8_lo, h8_hi,
    h9_lo, h9_hi, _, _, _, _, _, _, _, _⟩ := log_brackets_two_to_thirteen
  obtain ⟨hc3_hi, hc5_hi, hc7_hi, hc9_hi⟩ := rpow_neg_three_quarters_bounds_cubic
  let Qfn : ℝ → ℝ := coalescedFn 3 17 (3 / 40)
  have hma := coalescedFn_odd_monotone_and_antitone (m := 3) (k := 8) (by omega)
    (by norm_num : (0 : ℝ) < 3 / 40)
  have hustar_eq : ((3 : ℕ) : ℝ) / (((3 + (2 * 8 + 1) : ℕ) : ℝ) * (3 / 40)) = 2 := by norm_num
  have hQ_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 2 → Qfn a ≤ Qfn b := by
    intro a b ha hab hb; exact hma.1 ha hab (by rwa [hustar_eq])
  have hQ_anti : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b → Qfn b ≤ Qfn a := by
    intro a b ha hab; exact hma.2 (by rwa [hustar_eq]) hab
  have hterm_eq : ∀ k : ℕ,
      coreShiftedOddTerm cubicCoalescedShiftedPoly s k =
        ((Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
            Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    intro k
    unfold coreShiftedOddTerm cubicCoalescedShiftedPoly
    rw [coalescedShiftedPoly_eval_eq, coalescedShiftedPoly_eval_eq]
  have hterm_norm : ∀ k : ℕ,
      ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s k‖ =
        |Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
            Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ))| *
          ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro k
    have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    rw [hterm_eq k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  have hterm0 : coreShiftedOddTerm cubicCoalescedShiftedPoly s 0 = (Qfn (Real.log 2) : ℂ) := by
    rw [hterm_eq 0]
    have hq0 : Qfn 0 = 0 := by dsimp only [Qfn, coalescedFn]; ring
    norm_num [hq0, Complex.one_cpow]
  have hlead_lo : Qfn (69314 / 100000) ≤ Qfn (Real.log 2) :=
    hQ_mono (by norm_num) h2_lo.le (by linarith only [h2_hi])
  have hfin_step : ∀ {k : ℕ} {l_odd u_ev c_rp : ℝ},
      0 ≤ l_odd → l_odd ≤ Real.log ((2 * k + 1 : ℕ) : ℝ) →
      Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ u_ev → u_ev ≤ 2 →
      ((2 * k + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ c_rp →
      ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s k‖ ≤ (Qfn u_ev - Qfn l_odd) * c_rp := by
    intro k l_odd u_ev c_rp hl0 hl_le hu_le hu_top hrp_c
    rw [hterm_norm k]
    have hlg_le : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ Real.log ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))
    have hq12 : Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ)) ≤ Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) :=
      hQ_mono (hl0.trans hl_le) hlg_le (hu_le.trans hu_top)
    have hq_hi : Qfn (Real.log ((2 * k + 2 : ℕ) : ℝ)) ≤ Qfn u_ev :=
      hQ_mono ((hl0.trans hl_le).trans hlg_le) hu_le hu_top
    have hq_lo : Qfn l_odd ≤ Qfn (Real.log ((2 * k + 1 : ℕ) : ℝ)) :=
      hQ_mono hl0 hl_le ((hlg_le.trans hu_le).trans hu_top)
    have hrp : ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re) ≤ c_rp :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
        (by linarith only [hs])).trans hrp_c
    rw [abs_of_nonneg (sub_nonneg.mpr hq12)]
    exact mul_le_mul (by linarith only [hq_hi, hq_lo]) hrp
      (Real.rpow_nonneg (by positivity) _) (by linarith only [hq_lo, hq12, hq_hi])
  have hk1_ub : ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s 1‖ ≤
      (Qfn (138630 / 100000) - Qfn (10941 / 10000)) * (439 / 1000) :=
    hfin_step (by norm_num) (by norm_num; linarith only [h3_lo])
      (by norm_num; linarith only [h4_hi]) (by norm_num) (by norm_num; exact hc3_hi)
  have hk2_ub : ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s 2‖ ≤
      (Qfn (179365 / 100000) - Qfn (16050 / 10000)) * (3 / 10) :=
    hfin_step (by norm_num) (by norm_num; linarith only [h5_lo])
      (by norm_num; linarith only [h6_hi]) (by norm_num) (by norm_num; exact hc5_hi)
  -- `k = 3` (`[log 7, log 8]` straddles `u_star = 2`):
  have hk3_ub : ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s 3‖ ≤
      (Qfn 2 - Qfn (207945 / 100000)) * (233 / 1000) := by
    rw [hterm_norm 3]
    have h7 : ((2 * 3 + 1 : ℕ) : ℝ) = 7 := by norm_num
    have h8 : ((2 * 3 + 2 : ℕ) : ℝ) = 8 := by norm_num
    rw [h7, h8]
    have hq7_hi : Qfn (Real.log 7) ≤ Qfn 2 :=
      hQ_mono (by linarith only [h7_lo]) (by linarith only [h7_hi]) le_rfl
    have hq7_lo : Qfn (19365 / 10000) ≤ Qfn (Real.log 7) :=
      hQ_mono (by norm_num) h7_lo.le (by linarith only [h7_hi])
    have hq8_hi : Qfn (Real.log 8) ≤ Qfn 2 :=
      hQ_anti le_rfl (by linarith only [h8_lo])
    have hq8_lo : Qfn (207945 / 100000) ≤ Qfn (Real.log 8) :=
      hQ_anti (by linarith only [h8_lo]) h8_hi.le
    have hcmp_8_7 : Qfn (207945 / 100000) ≤ Qfn (19365 / 10000) := by
      dsimp only [Qfn, coalescedFn]; norm_num
    have habs_diff : |Qfn (Real.log 8) - Qfn (Real.log 7)| ≤
        Qfn 2 - Qfn (207945 / 100000) :=
      abs_le.mpr ⟨by linarith only [hq8_lo, hq7_hi],
        by linarith only [hq8_hi, hq7_lo, hcmp_8_7]⟩
    have hrp7 : (7 : ℝ) ^ (-s.re) ≤ 233 / 1000 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])).trans hc7_hi
    exact mul_le_mul habs_diff hrp7 (Real.rpow_nonneg (by norm_num) _)
      (by linarith only [hq8_lo, hq8_hi])
  -- `k ≥ 4` (`k = m + 4`, `2m + 9 ≥ 9`) via `antitone_and_nonneg_polySum_mul_exp`:
  have hqd_nn : ∀ {u : ℝ}, 2 ≤ u → 0 ≤ -coalescedFnDeriv 3 17 (3 / 40) u := by
    intro u hu
    have hsq2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hsq16 : 0 ≤ (1 - (3 / 40 : ℝ) * u) ^ 16 := by
      rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul]
      exact pow_nonneg (sq_nonneg _) 8
    have heq : -coalescedFnDeriv 3 17 (3 / 40) u =
        u ^ 2 * (1 - (3 / 40 : ℝ) * u) ^ 16 * ((3 / 2 : ℝ) * u - 3) := by
      unfold coalescedFnDeriv; norm_num; ring
    rw [heq]
    exact mul_nonneg (mul_nonneg hsq2 hsq16) (by linarith only [hu])
  have hG_lap := antitone_and_nonneg_polySum_mul_exp 19 g317Coeff
    (σ₀ := 3 / 4) (u_star := 2) (by norm_num)
    (by unfold coalescedFnDeriv; fun_prop) g317_ode hqd_nn
  let F : ℕ → ℝ := fun m =>
    polySum 19 g317Coeff (Real.log ((2 * m + 9 : ℕ) : ℝ)) *
      Real.exp (-(3 / 4 : ℝ) * Real.log ((2 * m + 9 : ℕ) : ℝ))
  have hF_nn : ∀ m : ℕ, 0 ≤ F m := by
    intro m
    have ha_ge : 2 ≤ Real.log ((2 * m + 9 : ℕ) : ℝ) :=
      (by linarith only [h9_lo] : (2 : ℝ) ≤ Real.log 9).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 9 ≤ 2 * m + 9)))
    exact (hG_lap.2.2 ha_ge).1
  have hk4_step : ∀ m : ℕ,
      ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 4)‖ ≤
        (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * (F m - F (m + 1)) := by
    intro m
    have hidx1 : 2 * (m + 4) + 1 = 2 * m + 9 := by omega
    have hidx2 : 2 * (m + 4) + 2 = 2 * m + 10 := by omega
    have hidx3 : 2 * (m + 1) + 9 = 2 * m + 11 := by omega
    rw [hterm_norm (m + 4), hidx1, hidx2]
    set a : ℝ := Real.log ((2 * m + 9 : ℕ) : ℝ)
    set b : ℝ := Real.log ((2 * m + 10 : ℕ) : ℝ)
    set c : ℝ := Real.log ((2 * m + 11 : ℕ) : ℝ)
    have ha_ge : 2 ≤ a :=
      (by linarith only [h9_lo] : (2 : ℝ) ≤ Real.log 9).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 9 ≤ 2 * m + 9)))
    have hab : a ≤ b :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * m + 9 ≤ 2 * m + 10))
    have hbc : b ≤ c :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * m + 10 ≤ 2 * m + 11))
    have hq_anti : Qfn b ≤ Qfn a := hQ_anti ha_ge hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq_anti)]
    have hrp_s : ((2 * m + 9 : ℕ) : ℝ) ^ (-s.re) ≤ ((2 * m + 9 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * m + 9))
        (by linarith only [hs])
    have hrat_109 : ((2 * m + 10 : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * ((2 * m + 9 : ℕ) : ℝ) := by
      have hnat : (9 : ℝ) * ((2 * m + 10 : ℕ) : ℝ) ≤ 10 * ((2 * m + 9 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 9 * (2 * m + 10) ≤ 10 * (2 * m + 9))
      linarith only [hnat]
    have hrp_prod : (10 / 9 : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * m + 9 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        ((2 * m + 10 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hrat_109 (by norm_num)
    have hcancel_109 :
        (10 / 9 : ℝ) ^ (3 / 4 : ℝ) *
            ((10 / 9 : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * m + 9 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) =
          ((2 * m + 9 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 10 / 9),
        show (3 / 4 : ℝ) + -(3 / 4 : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
    have hexp_b : ((2 * m + 10 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = Real.exp (-(3 / 4 : ℝ) * b) := by
      dsimp only [b]; rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have hrp_ub : ((2 * m + 9 : ℕ) : ℝ) ^ (-s.re) ≤
        (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * b) := by
      calc ((2 * m + 9 : ℕ) : ℝ) ^ (-s.re)
          ≤ ((2 * m + 9 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := hrp_s
        _ = (10 / 9 : ℝ) ^ (3 / 4 : ℝ) *
              ((10 / 9 : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * m + 9 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) :=
            hcancel_109.symm
        _ ≤ (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * ((2 * m + 10 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp_prod (by positivity)
        _ = (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * b) := by rw [hexp_b]
    let φ : ℝ → ℝ := fun u => (-coalescedFnDeriv 3 17 (3 / 40) u) * Real.exp (-(3 / 4 : ℝ) * u)
    have hφ_cont : Continuous φ := by unfold φ coalescedFnDeriv; fun_prop
    have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := b) (f := fun u => -Qfn u)
      (f' := fun u => -coalescedFnDeriv 3 17 (3 / 40) u)
      (fun u _ => (hasDerivAt_coalescedFn (by omega) (by omega) (3 / 40) u).neg)
      ((by unfold coalescedFnDeriv; fun_prop : Continuous _).intervalIntegrable a b)
    have hq_int : (Qfn a - Qfn b) * Real.exp (-(3 / 4 : ℝ) * b) ≤ ∫ u in a..b, φ u := by
      have heq : (Qfn a - Qfn b) * Real.exp (-(3 / 4 : ℝ) * b) =
          ∫ u in a..b, (-coalescedFnDeriv 3 17 (3 / 40) u) * Real.exp (-(3 / 4 : ℝ) * b) := by
        rw [intervalIntegral.integral_mul_const, hftc_q]; ring
      rw [heq]
      refine intervalIntegral.integral_mono_on hab
        ((by unfold coalescedFnDeriv; fun_prop : Continuous _).intervalIntegrable a b)
        (hφ_cont.intervalIntegrable a b) fun u hu => ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hu.2])) (hqd_nn (ha_ge.trans hu.1))
    have hbc_nn : 0 ≤ ∫ u in b..c, φ u :=
      intervalIntegral.integral_nonneg hbc fun u hu =>
        mul_nonneg (hqd_nn (ha_ge.trans (hab.trans hu.1))) (Real.exp_pos _).le
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) a b)
      (hφ_cont.intervalIntegrable (μ := volume) b c)
    have hftc_G := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := c)
      (f := fun x => -polySum 19 g317Coeff x * Real.exp (-(3 / 4 : ℝ) * x)) (f' := φ)
      (fun u _ => hG_lap.1 u) (hφ_cont.intervalIntegrable a c)
    have hac_eq : ∫ u in a..c, φ u = F m - F (m + 1) := by
      rw [hftc_G]; dsimp only [F, a, c]; rw [hidx3]; ring
    have hint_le : (Qfn a - Qfn b) * Real.exp (-(3 / 4 : ℝ) * b) ≤ F m - F (m + 1) := by
      linarith only [hq_int, hbc_nn, hadj, hac_eq]
    calc (Qfn a - Qfn b) * ((2 * m + 9 : ℕ) : ℝ) ^ (-s.re)
        ≤ (Qfn a - Qfn b) * ((10 / 9 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left hrp_ub (sub_nonneg.mpr hq_anti)
      _ = (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * ((Qfn a - Qfn b) * Real.exp (-(3 / 4 : ℝ) * b)) := by ring
      _ ≤ (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * (F m - F (m + 1)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hk4_tel : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 4)‖ ≤
        (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * (F 0 - F M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hst := hk4_step M
      linarith only [ih, hst]
  have hF0_ub : (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * F 0 ≤ (21 / 100) * (263 / 1000) := by
    have hF0_eq : F 0 = polySum 19 g317Coeff (Real.log 9) * (9 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      dsimp only [F]
      have h9_eq : ((2 * 0 + 9 : ℕ) : ℝ) = 9 := by norm_num
      rw [h9_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)]
      congr 2; ring
    have hg9_nn : 0 ≤ polySum 19 g317Coeff (Real.log 9) :=
      (hG_lap.2.2 (by linarith only [h9_lo])).2
    have hg9_ub : polySum 19 g317Coeff (Real.log 9) ≤ 263 / 1000 :=
      g317_ub_at_log9 (by linarith only [h9_lo]) (by linarith only [h9_hi])
    rw [hF0_eq]
    calc (10 / 9 : ℝ) ^ (3 / 4 : ℝ) *
            (polySum 19 g317Coeff (Real.log 9) * (9 : ℝ) ^ (-(3 / 4 : ℝ)))
        = (((10 / 9 : ℝ) ^ (3 / 4 : ℝ)) * ((9 : ℝ) ^ (-(3 / 4 : ℝ)))) *
            polySum 19 g317Coeff (Real.log 9) := by ring
      _ ≤ (21 / 100) * (263 / 1000) := mul_le_mul hc9_hi hg9_ub hg9_nn (by norm_num)
  have hk4_partial : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 4)‖ ≤
        (21 / 100) * (263 / 1000) := by
    intro M
    have hnnM : 0 ≤ (10 / 9 : ℝ) ^ (3 / 4 : ℝ) * F M := mul_nonneg (by positivity) (hF_nn M)
    linarith only [hk4_tel M, hnnM, hF0_ub]
  have hsum4 : Summable (fun m : ℕ =>
      ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 4)‖) :=
    summable_of_sum_range_le (fun m => norm_nonneg _) hk4_partial
  have hk4_tsum : ∑' m : ℕ,
      ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 4)‖ ≤ (21 / 100) * (263 / 1000) :=
    le_of_tendsto' hsum4.hasSum.tendsto_sum_nat hk4_partial
  have hsum_norm : Summable (fun k : ℕ =>
      ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s k‖) :=
    (summable_nat_add_iff 4).mp hsum4
  refine ⟨hsum_norm, ?_⟩
  have hsum : Summable (coreShiftedOddTerm cubicCoalescedShiftedPoly s) := hsum_norm.of_norm
  have hsum_norm1 : Summable (fun m : ℕ =>
      ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)‖) :=
    (summable_nat_add_iff 1).mpr hsum_norm
  have hsplit_head : coreShiftedOddSeries cubicCoalescedShiftedPoly s =
      (Qfn (Real.log 2) : ℂ) +
        ∑' m : ℕ, coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1) := by
    unfold coreShiftedOddSeries
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm0]
  have htail_norm :
      ‖∑' m : ℕ, coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)‖ ≤
        (Qfn (138630 / 100000) - Qfn (10941 / 10000)) * (439 / 1000) +
        (Qfn (179365 / 100000) - Qfn (16050 / 10000)) * (3 / 10) +
        (Qfn 2 - Qfn (207945 / 100000)) * (233 / 1000) +
        (21 / 100) * (263 / 1000) := by
    have htn := norm_tsum_le_tsum_norm hsum_norm1
    have hsp3 : (∑' m : ℕ, ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)‖) =
        (∑ m ∈ Finset.range 3, ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)‖) +
          ∑' m : ℕ, ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 4)‖ := by
      simpa only [Nat.add_assoc] using (hsum_norm1.sum_add_tsum_nat_add 3).symm
    have hsp13 : (∑ m ∈ Finset.range 3,
          ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)‖) =
        ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s 1‖ +
        ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s 2‖ +
        ‖coreShiftedOddTerm cubicCoalescedShiftedPoly s 3‖ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith only [htn, hsp3, hsp13, hk1_ub, hk2_ub, hk3_ub, hk4_tsum]
  have hre_tail :
      -‖∑' m : ℕ, coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)‖ ≤
        (∑' m : ℕ, coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have hnum_margin : (1 / 45 : ℝ) <
      Qfn (69314 / 100000) -
        ((Qfn (138630 / 100000) - Qfn (10941 / 10000)) * (439 / 1000) +
          (Qfn (179365 / 100000) - Qfn (16050 / 10000)) * (3 / 10) +
          (Qfn 2 - Qfn (207945 / 100000)) * (233 / 1000) +
          (21 / 100) * (263 / 1000)) := by
    dsimp only [Qfn, coalescedFn]
    norm_num
  have hre_eq : (coreShiftedOddSeries cubicCoalescedShiftedPoly s).re =
      Qfn (Real.log 2) +
        (∑' m : ℕ, coreShiftedOddTerm cubicCoalescedShiftedPoly s (m + 1)).re := by
    rw [hsplit_head, Complex.add_re, Complex.ofReal_re]
  linarith only [hre_eq, hlead_lo, hre_tail, htail_norm, hnum_margin]

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet

end
