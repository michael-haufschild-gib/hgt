import GaloisForLFunctions.RHTower.Sieve.TriangularInversion
import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic

/-!
# Hyperbolic Strip Geometry, Octave Support Boundary, and 1D/2D Periodic Completion

This module establishes the curved hyperbolic-strip geometry, octave ratio support boundary, and
1D/2D periodic completion bounds underlying prime-dilation dispersion on the balanced product box
`(X, 2 X]^2`:

1. **Sharp octave ratio boundary (`1 / 4 < p / q < 4`) at balanced targets `T ≥ 5 X^2`**
   (`balancedProductCount_mul_eq_zero_of_four_mul_le`,
   `dilatedProductDensity_mul_eq_zero_of_four_mul_le`):
   whenever `T ≥ 5 X^2` and `4 p ≤ q` (`p > 0`), both the discrete balanced product correlation
   `d_X(T - p r) * d_X(T - q r)` (`∀ r : ℕ`) and the continuous archimedean density product
   `ρ_X(T - p t) * ρ_X(T - q t)` (`∀ t : ℝ`) vanish identically.

2. **Hyperbolic sublevel area antiderivative, reciprocal slice identity, and strip Fubini change of
   variables** (`hasDerivAt_hyperbolicSublevelArea`, `hyperbolicSublevelArea_sub_eq_integral_density`,
   `integral_inv_hyperbolicSlice_eq_density`, `integral_hyperbolicStrip_div_eq_density_overlap`):
   - `HasDerivAt (hyperbolicSublevelArea X) (balancedArchDensity X u) u` holds at every `u ∈ ℝ`,
     giving `A_X(b) - A_X(a) = ∫_a^b ρ_X(u) du`;
   - `∫_X^{2 X} 1_{X < w / y ≤ 2 X} (1 / y) dy = ρ_X(w)` for every `w ∈ ℝ`;
   - `(1 / p) ∫_X^{2 X} F_R(y) / y dy = ∫_0^R ρ_X(T - p t) ρ_X(T - q t) dt`.

3. **Telescoping `K`-rectangle hyperbolic sublevel bracket**
   (`hyperbolicSublevel_subset_and_bracket_diff_le`):
   partitioning `(X, 2 X]` into `K ≥ 1` blocks brackets `{(m, n) ∈ (X, 2 X]^2 : m n ≤ u}` between
   disjoint lower and upper rectangle unions whose cardinality difference is at most `X^2 / K + X`.

4. **1D bounded-variation periodic completion and 2D product-periodic rectangle completion**
   (`periodic_sup_without_bv_counterexample`, `norm_sum_periodic_bv_sub_mean_le`,
   `norm_sum_productPeriodic_rect_sub_mean_le`):
   - supremum control `|w(r)| ≤ 1` without bounded variation fails at `L = 2`, `g(r) = w(r) = (-1)^r`
     with exact linear discrepancy `R`;
   - bounded variation gives `‖∑_{r=1}^R w(r) g(r) - μ_L(g) ∑_{r=1}^R w(r)‖`
     `≤ 2 B L (|w(R)| + ∑_{r=1}^{R-1} |w(r+1) - w(r)|)`;
   - on any 2D product rectangle `U × V = (a₁, b₁] × (a₂, b₂]`, any `L`-periodic `‖g‖ ≤ B` satisfies
     `‖∑_{m ∈ U} ∑_{n ∈ V} g(m n) - L_U L_V M_L(g)‖ ≤ B ((L_U + L_V) L + L^2)`.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset Filter MeasureTheory Complex
open scoped BigOperators Classical Topology

noncomputable section
set_option autoImplicit false

/-! ## §1. Sharp Octave Ratio Support Boundary (`1 / 4 < p / q < 4`) -/

/-- Discrete balanced product multiplicity `d_X(v) = #{(m, n) ∈ (X, 2 X]^2 : m n = v}`. -/
def balancedBoxProductCount (X v : ℕ) : ℕ :=
  (((Finset.Ioc X (2 * X)) ×ˢ (Finset.Ioc X (2 * X))).filter
    (fun mn : ℕ × ℕ => mn.1 * mn.2 = v)).card

/-- Continuous archimedean balanced product density `ρ_X : ℝ → ℝ` supported on `(X^2, 4 X^2)`. -/
def balancedArchDensity (X v : ℝ) : ℝ :=
  if v ≤ X ^ 2 then 0
  else if v ≤ 2 * X ^ 2 then Real.log (v / X ^ 2)
  else if v < 4 * X ^ 2 then Real.log (4 * X ^ 2 / v)
  else 0

private lemma balancedBoxProductCount_eq_zero_of_out {X v : ℕ}
    (hv : v ≤ X ^ 2 ∨ 4 * X ^ 2 < v) :
    balancedBoxProductCount X v = 0 := by
  unfold balancedBoxProductCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro mn hmn hmne
  rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
  rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
  rcases Finset.mem_Ioc.mp hn with ⟨hn1, hn2⟩
  rcases hv with hlow | hhigh
  · have hgt : X ^ 2 < mn.1 * mn.2 := by nlinarith
    omega
  · have hle : mn.1 * mn.2 ≤ 4 * X ^ 2 := by nlinarith
    omega

/-- **Discrete Far-Ratio Prime-Dilation Vanishing:**
for any `X, T, p, q, r : ℕ` with `5 X^2 ≤ T` and `4 p ≤ q`,
`balancedBoxProductCount X (T - p * r) * balancedBoxProductCount X (T - q * r) = 0`. -/
theorem balancedProductCount_mul_eq_zero_of_four_mul_le
    {X T p q : ℕ} (hT : 5 * X ^ 2 ≤ T) (hpq : 4 * p ≤ q) (r : ℕ) :
    balancedBoxProductCount X (T - p * r) * balancedBoxProductCount X (T - q * r) = 0 := by
  by_cases h1 : balancedBoxProductCount X (T - p * r) = 0
  · rw [h1, zero_mul]
  · have hlow_p : ¬ (T - p * r ≤ X ^ 2) :=
      fun h => h1 (balancedBoxProductCount_eq_zero_of_out (Or.inl h))
    have hhigh_p : ¬ (4 * X ^ 2 < T - p * r) :=
      fun h => h1 (balancedBoxProductCount_eq_zero_of_out (Or.inr h))
    push_neg at hlow_p hhigh_p
    have hpr_lt_T : p * r < T := by omega
    have hqr_ge : T - X ^ 2 ≤ q * r := by
      have h4 : 4 * (p * r) ≤ q * r := by
        calc
          4 * (p * r) = (4 * p) * r := (mul_assoc 4 p r).symm
          _ ≤ q * r := Nat.mul_le_mul_right r hpq
      omega
    have hq_out : T - q * r ≤ X ^ 2 := by omega
    rw [balancedBoxProductCount_eq_zero_of_out (Or.inl hq_out), mul_zero]

private lemma balancedArchDensity_nonneg {X : ℝ} (hX : 0 < X) (v : ℝ) :
    0 ≤ balancedArchDensity X v := by
  unfold balancedArchDensity
  split_ifs with h1 h2 h3
  · exact le_rfl
  · push_neg at h1
    exact Real.log_nonneg ((one_le_div (sq_pos_of_pos hX)).mpr h1.le)
  · push_neg at h1 h2
    have hv_pos : 0 < v := lt_trans (by positivity) h2
    exact Real.log_nonneg ((one_le_div hv_pos).mpr h3.le)
  · exact le_rfl

private lemma balancedArchDensity_le_log_two {X : ℝ} (hX : 0 < X) (v : ℝ) :
    balancedArchDensity X v ≤ Real.log 2 := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  unfold balancedArchDensity
  split_ifs with h1 h2 h3
  · exact hlog2_nn
  · push_neg at h1
    have hX2 : 0 < X ^ 2 := sq_pos_of_pos hX
    refine Real.log_le_log (div_pos (lt_trans hX2 h1) hX2) ?_
    rw [div_le_iff₀ hX2]
    exact h2
  · push_neg at h1 h2
    have hX2 : 0 < X ^ 2 := sq_pos_of_pos hX
    have hv_pos : 0 < v := lt_trans (by positivity) h2
    refine Real.log_le_log (div_pos (by positivity) hv_pos) ?_
    rw [div_le_iff₀ hv_pos]
    linarith
  · exact hlog2_nn

/-- **Continuous Far-Ratio Prime-Dilation Density Vanishing:**
for `X > 0`, `5 X^2 ≤ T`, `0 < p`, `4 p ≤ q`, and every `t ∈ ℝ`,
`balancedArchDensity X (T - p * t) * balancedArchDensity X (T - q * t) = 0`. -/
theorem dilatedProductDensity_mul_eq_zero_of_four_mul_le
    {X T p q : ℝ} (hX : 0 < X) (hT : 5 * X ^ 2 ≤ T) (hp : 0 < p) (hpq : 4 * p ≤ q) (t : ℝ) :
    balancedArchDensity X (T - p * t) * balancedArchDensity X (T - q * t) = 0 := by
  by_cases h1 : balancedArchDensity X (T - p * t) = 0
  · rw [h1, zero_mul]
  · have hlt4 : T - p * t < 4 * X ^ 2 := by
      by_contra hge
      push_neg at hge
      have hz : balancedArchDensity X (T - p * t) = 0 := by
        unfold balancedArchDensity
        split_ifs with c1 c2 c3
        · rfl
        · linarith [sq_pos_of_pos hX]
        · linarith
        · rfl
      exact h1 hz
    have hpt_gt : X ^ 2 < p * t := by linarith
    have ht_pos : 0 < t := by
      by_contra hle
      push_neg at hle
      have : p * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hle
      linarith [sq_pos_of_pos hX]
    have hqt_gt : T - X ^ 2 < q * t := by
      have h4 : 4 * (p * t) ≤ q * t := by nlinarith
      linarith
    have hq_le : T - q * t ≤ X ^ 2 := by linarith
    have hz2 : balancedArchDensity X (T - q * t) = 0 := by
      unfold balancedArchDensity
      rw [if_pos hq_le]
    rw [hz2, mul_zero]

/-! ## §2. Hyperbolic Sublevel Antiderivative, Reciprocal Slice, and Strip Fubini Identity -/

/-- Closed-form continuous hyperbolic sublevel area `A_X(u)` of
`{(x, y) ∈ [X, 2 X]^2 : x y ≤ u}`. -/
def hyperbolicSublevelArea (X u : ℝ) : ℝ :=
  if u ≤ X ^ 2 then 0
  else if u ≤ 2 * X ^ 2 then u * Real.log (u / X ^ 2) - u + X ^ 2
  else if u < 4 * X ^ 2 then u * Real.log (4 * X ^ 2 / u) + u - 3 * X ^ 2
  else X ^ 2

private lemma continuous_balancedArchDensity {X : ℝ} (hX : 0 < X) :
    Continuous (balancedArchDensity X) := by
  have hX2 : 0 < X ^ 2 := sq_pos_of_pos hX
  -- Closed continuous representation without branch jumps:
  -- `balancedArchDensity X v = Real.log (min (max v (X^2)) (2 X^2) / X^2) - Real.log (min (max v (2 X^2)) (4 X^2) / (2 X^2))`
  let f1 : ℝ → ℝ := fun v => Real.log (min (max v (X ^ 2)) (2 * X ^ 2) / X ^ 2)
  let f2 : ℝ → ℝ := fun v => Real.log (min (max v (2 * X ^ 2)) (4 * X ^ 2) / (2 * X ^ 2))
  have hf1_cont : Continuous f1 := by
    refine Real.continuousOn_log.comp_continuous
      (((continuous_id.max continuous_const).min continuous_const).div_const _) fun v => ?_
    have hmin_pos : 0 < min (max v (X ^ 2)) (2 * X ^ 2) :=
      lt_min (lt_of_lt_of_le hX2 (le_max_right _ _)) (by positivity)
    exact (div_pos hmin_pos hX2).ne'
  have hf2_cont : Continuous f2 := by
    refine Real.continuousOn_log.comp_continuous
      (((continuous_id.max continuous_const).min continuous_const).div_const _) fun v => ?_
    have hmin_pos : 0 < min (max v (2 * X ^ 2)) (4 * X ^ 2) :=
      lt_min (lt_of_lt_of_le (by positivity) (le_max_right _ _)) (by positivity)
    exact (div_pos hmin_pos (by positivity)).ne'
  have heq : balancedArchDensity X = fun v => f1 v - f2 v := by
    ext v
    dsimp only [f1, f2]
    unfold balancedArchDensity
    by_cases h1 : v ≤ X ^ 2
    · rw [if_pos h1, max_eq_right h1, min_eq_left (by linarith),
        max_eq_right (by linarith : v ≤ 2 * X ^ 2), min_eq_left (by linarith),
        div_self hX2.ne', div_self (by positivity : (2 * X ^ 2 : ℝ) ≠ 0), Real.log_one, sub_self]
    · push_neg at h1
      rw [if_neg (not_le.mpr h1), max_eq_left h1.le]
      by_cases h2 : v ≤ 2 * X ^ 2
      · rw [if_pos h2, min_eq_left h2, max_eq_right h2, min_eq_left (by linarith),
          div_self (by positivity : (2 * X ^ 2 : ℝ) ≠ 0), Real.log_one, sub_zero]
      · push_neg at h2
        rw [if_neg (not_le.mpr h2), min_eq_right h2.le, max_eq_left h2.le]
        have h2div : 2 * X ^ 2 / X ^ 2 = 2 := by field_simp [hX2.ne']
        by_cases h3 : v < 4 * X ^ 2
        · rw [if_pos h3, min_eq_left h3.le, h2div]
          have hv_pos : 0 < v := lt_trans (by positivity) h2
          rw [ ← Real.log_div (by norm_num) (div_pos hv_pos (by positivity)).ne']
          congr 1
          field_simp [hX2.ne', hv_pos.ne']
          ring
        · push_neg at h3
          rw [if_neg (not_lt.mpr h3), min_eq_right h3, h2div]
          have h4div : 4 * X ^ 2 / (2 * X ^ 2) = 2 := by field_simp [hX2.ne']; ring
          rw [h4div, sub_self]
  rw [heq]
  exact hf1_cont.sub hf2_cont

private lemma ae_ne_real (c : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ c := by
  rw [ae_iff]
  simpa only [Classical.not_not, Set.setOf_eq_eq_singleton] using (measure_singleton c)

/-- **Everywhere Differentiability of Hyperbolic Sublevel Area:**
for `X > 0` and every `u ∈ ℝ`,
`HasDerivAt (hyperbolicSublevelArea X) (balancedArchDensity X u) u`. -/
theorem hasDerivAt_hyperbolicSublevelArea {X : ℝ} (hX : 0 < X) (u : ℝ) :
    HasDerivAt (hyperbolicSublevelArea X) (balancedArchDensity X u) u := by
  have hX2 : 0 < X ^ 2 := sq_pos_of_pos hX
  let p1 : ℝ → ℝ := fun _ => 0
  let p2 : ℝ → ℝ := fun v => v * Real.log (v / X ^ 2) - v + X ^ 2
  let p3 : ℝ → ℝ := fun v => v * Real.log (4 * X ^ 2 / v) + v - 3 * X ^ 2
  let p4 : ℝ → ℝ := fun _ => X ^ 2
  have hp2_deriv : ∀ {v : ℝ}, 0 < v → HasDerivAt p2 (Real.log (v / X ^ 2)) v := by
    intro v hv
    dsimp only [p2]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (t / X ^ 2)) ((1 / X ^ 2) / (v / X ^ 2)) v :=
      ((hasDerivAt_id v).div_const (X ^ 2)).log (div_pos hv hX2).ne'
    have hmul : HasDerivAt (fun t : ℝ => t * Real.log (t / X ^ 2))
        (1 * Real.log (v / X ^ 2) + v * ((1 / X ^ 2) / (v / X ^ 2))) v :=
      (hasDerivAt_id v).mul hlog
    have hfull := (hmul.sub (hasDerivAt_id v)).add (hasDerivAt_const v (X ^ 2))
    have hsimp : 1 * Real.log (v / X ^ 2) + v * ((1 / X ^ 2) / (v / X ^ 2)) - 1 + 0 =
        Real.log (v / X ^ 2) := by
      field_simp [hX2.ne', hv.ne']
      ring
    rwa [hsimp] at hfull
  have hp3_deriv : ∀ {v : ℝ}, 0 < v → HasDerivAt p3 (Real.log (4 * X ^ 2 / v)) v := by
    intro v hv
    dsimp only [p3]
    have hdiv : HasDerivAt (fun t : ℝ => 4 * X ^ 2 / t) (-(4 * X ^ 2) / v ^ 2) v := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, sq] using
        (hasDerivAt_inv hv.ne').const_mul (4 * X ^ 2)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (4 * X ^ 2 / t))
        ((-(4 * X ^ 2) / v ^ 2) / (4 * X ^ 2 / v)) v :=
      hdiv.log (div_pos (by positivity) hv).ne'
    have hmul : HasDerivAt (fun t : ℝ => t * Real.log (4 * X ^ 2 / t))
        (1 * Real.log (4 * X ^ 2 / v) + v * ((-(4 * X ^ 2) / v ^ 2) / (4 * X ^ 2 / v))) v :=
      (hasDerivAt_id v).mul hlog
    have hfull := (hmul.add (hasDerivAt_id v)).sub (hasDerivAt_const v (3 * X ^ 2))
    have hsimp :
        1 * Real.log (4 * X ^ 2 / v) + v * ((-(4 * X ^ 2) / v ^ 2) / (4 * X ^ 2 / v)) + 1 - 0 =
          Real.log (4 * X ^ 2 / v) := by
      field_simp [hX2.ne', hv.ne']
      ring
    rwa [hsimp] at hfull
  -- Glue `p3` and `p4` across `4 X^2`, then glue `p2`, then glue `p1`
  let f34 : ℝ → ℝ := fun v => if v ≤ 4 * X ^ 2 then p3 v else p4 v
  let g34 : ℝ → ℝ := fun v => if v < 4 * X ^ 2 then Real.log (4 * X ^ 2 / v) else 0
  have hd34 : ∀ v : ℝ, 0 < v → HasDerivAt f34 (g34 v) v := by
    intro v hv
    -- Glue on `(0, ∞)` by splitting around `4 X^2`
    rcases lt_trichotomy v (4 * X ^ 2) with hlt | rfl | hgt
    · have h0 : g34 v = Real.log (4 * X ^ 2 / v) := if_pos hlt
      rw [h0]
      refine (hp3_deriv hv).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with x hx using if_pos hx.le
    · have hg0 : g34 (4 * X ^ 2) = 0 := if_neg (lt_irrefl _)
      rw [hg0]
      have hlog0 : Real.log (4 * X ^ 2 / (4 * X ^ 2)) = 0 := by
        rw [div_self (by positivity), Real.log_one]
      have hd_left : HasDerivWithinAt f34 0 (Set.Iic (4 * X ^ 2)) (4 * X ^ 2) := by
        have h1 := hp3_deriv (by positivity : (0 : ℝ) < 4 * X ^ 2)
        rw [hlog0] at h1
        exact h1.hasDerivWithinAt.congr (fun x hx => if_pos hx) (if_pos le_rfl)
      have hp3_4 : p3 (4 * X ^ 2) = p4 (4 * X ^ 2) := by
        dsimp only [p3, p4]; rw [hlog0]; ring
      have hd_right : HasDerivWithinAt f34 0 (Set.Ici (4 * X ^ 2)) (4 * X ^ 2) := by
        have h2 : HasDerivAt p4 0 (4 * X ^ 2) := hasDerivAt_const _ _
        exact h2.hasDerivWithinAt.congr
          (fun x hx => by
            rcases eq_or_lt_of_le hx with rfl | hgt
            · rw [if_pos le_rfl, hp3_4]
            · exact if_neg (not_le.mpr hgt))
          (by rw [if_pos le_rfl, hp3_4])
      have hun := hd_left.union hd_right
      have hset : Set.Iic (4 * X ^ 2) ∪ Set.Ici (4 * X ^ 2) = Set.univ := by
        ext x; simp [le_total x (4 * X ^ 2)]
      rwa [hset, hasDerivWithinAt_univ] at hun
    · have hg0 : g34 v = 0 := if_neg (not_lt.mpr hgt.le)
      rw [hg0]
      refine (hasDerivAt_const v (X ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with x hx using if_neg (not_le.mpr hx)
  let f234 : ℝ → ℝ := fun v => if v ≤ 2 * X ^ 2 then p2 v else f34 v
  let g234 : ℝ → ℝ := fun v =>
    if v ≤ 2 * X ^ 2 then Real.log (v / X ^ 2) else g34 v
  have hd234 : ∀ v : ℝ, 0 < v → HasDerivAt f234 (g234 v) v := by
    intro v hv
    rcases lt_trichotomy v (2 * X ^ 2) with hlt | rfl | hgt
    · have hg : g234 v = Real.log (v / X ^ 2) := if_pos hlt.le
      rw [hg]
      refine (hp2_deriv hv).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with x hx using if_pos hx.le
    · have hdiv1 : 2 * X ^ 2 / X ^ 2 = 2 := by field_simp [hX2.ne']
      have hdiv2 : 4 * X ^ 2 / (2 * X ^ 2) = 2 := by field_simp [hX2.ne']; ring
      have hg : g234 (2 * X ^ 2) = Real.log 2 := by
        dsimp only [g234]; rw [if_pos le_rfl, hdiv1]
      rw [hg]
      have hd_left : HasDerivWithinAt f234 (Real.log 2) (Set.Iic (2 * X ^ 2)) (2 * X ^ 2) := by
        have h1 := hp2_deriv (by positivity : (0 : ℝ) < 2 * X ^ 2)
        rw [hdiv1] at h1
        exact h1.hasDerivWithinAt.congr (fun x hx => if_pos hx) (if_pos le_rfl)
      have heq_2 : p2 (2 * X ^ 2) = f34 (2 * X ^ 2) := by
        dsimp only [p2, f34, p3]
        rw [if_pos (by linarith), hdiv1, hdiv2]
        ring
      have hd_right : HasDerivWithinAt f234 (Real.log 2) (Set.Ici (2 * X ^ 2)) (2 * X ^ 2) := by
        have h2 := hd34 (2 * X ^ 2) (by positivity)
        have hg34_2 : g34 (2 * X ^ 2) = Real.log 2 := by
          dsimp only [g34]; rw [if_pos (by linarith), hdiv2]
        rw [hg34_2] at h2
        exact h2.hasDerivWithinAt.congr
          (fun x hx => by
            rcases eq_or_lt_of_le hx with rfl | hgt
            · rw [if_pos le_rfl, heq_2]
            · exact if_neg (not_le.mpr hgt))
          (by rw [if_pos le_rfl, heq_2])
      have hun := hd_left.union hd_right
      have hset : Set.Iic (2 * X ^ 2) ∪ Set.Ici (2 * X ^ 2) = Set.univ := by
        ext x; simp [le_total x (2 * X ^ 2)]
      rwa [hset, hasDerivWithinAt_univ] at hun
    · have hg : g234 v = g34 v := if_neg (not_le.mpr hgt)
      rw [hg]
      refine (hd34 v hv).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with x hx using if_neg (not_le.mpr hx)
  -- Finally glue `p1 = 0` and `f234` across `X^2`
  have hf_eq : hyperbolicSublevelArea X = fun v => if v ≤ X ^ 2 then 0 else f234 v := by
    ext v
    unfold hyperbolicSublevelArea
    dsimp only [f234, f34, p2, p3, p4]
    by_cases h1 : v ≤ X ^ 2
    · simp [h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : v ≤ 2 * X ^ 2
      · simp [h2]
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : v < 4 * X ^ 2
        · rw [if_pos h3, if_pos h3.le]
        · push_neg at h3
          rw [if_neg (not_lt.mpr h3)]
          rcases eq_or_lt_of_le h3 with h3eq | h3gt
          · rw [← h3eq, if_pos le_rfl, div_self (by positivity), Real.log_one]
            ring
          · rw [if_neg (not_le.mpr h3gt)]
  have hg_eq : balancedArchDensity X u = if u ≤ X ^ 2 then 0 else g234 u := by
    unfold balancedArchDensity
    dsimp only [g234, g34]
    split_ifs <;> rfl
  rw [hf_eq, hg_eq]
  rcases lt_trichotomy u (X ^ 2) with hlt | rfl | hgt
  · rw [if_pos hlt.le]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with x hx using if_pos hx.le
  · rw [if_pos le_rfl]
    have hd_left : HasDerivWithinAt (fun v => if v ≤ X ^ 2 then 0 else f234 v) 0
        (Set.Iic (X ^ 2)) (X ^ 2) :=
      (hasDerivAt_const (X ^ 2) (0 : ℝ)).hasDerivWithinAt.congr
        (fun x hx => if_pos hx) (if_pos le_rfl)
    have heq_1 : (0 : ℝ) = f234 (X ^ 2) := by
      dsimp only [f234, p2]
      rw [if_pos (by linarith), div_self hX2.ne', Real.log_one]
      ring
    have hd_right : HasDerivWithinAt (fun v => if v ≤ X ^ 2 then 0 else f234 v) 0
        (Set.Ici (X ^ 2)) (X ^ 2) := by
      have h2 := hd234 (X ^ 2) hX2
      have hg234_1 : g234 (X ^ 2) = 0 := by
        dsimp only [g234]; rw [if_pos (by linarith), div_self hX2.ne', Real.log_one]
      rw [hg234_1] at h2
      exact h2.hasDerivWithinAt.congr
        (fun x hx => by
          rcases eq_or_lt_of_le hx with rfl | hgt
          · rw [if_pos le_rfl, heq_1]
          · exact if_neg (not_le.mpr hgt))
        (by rw [if_pos le_rfl, heq_1])
    have hun := hd_left.union hd_right
    have hset : Set.Iic (X ^ 2) ∪ Set.Ici (X ^ 2) = Set.univ := by
      ext x; simp [le_total x (X ^ 2)]
    rwa [hset, hasDerivWithinAt_univ] at hun
  · rw [if_neg (not_le.mpr hgt)]
    refine (hd234 u (lt_trans hX2 hgt)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with x hx using if_neg (not_le.mpr hx)

/-- **Fundamental Theorem of Calculus for Hyperbolic Sublevel Area:**
for `X > 0` and all `a, b ∈ ℝ`,
`hyperbolicSublevelArea X b - hyperbolicSublevelArea X a = ∫ u in a..b, balancedArchDensity X u`. -/
theorem hyperbolicSublevelArea_sub_eq_integral_density {X : ℝ} (hX : 0 < X) (a b : ℝ) :
    hyperbolicSublevelArea X b - hyperbolicSublevelArea X a =
      ∫ u in a..b, balancedArchDensity X u :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_hyperbolicSublevelArea hX u)
    ((continuous_balancedArchDensity hX).intervalIntegrable a b)).symm

/-- **Reciprocal-Logarithmic Slice Identity:**
for `X > 0` and every `w ∈ ℝ`,
`∫ y in X..(2 * X), (if X < w / y ∧ w / y ≤ 2 * X then 1 / y else 0) = balancedArchDensity X w`. -/
theorem integral_inv_hyperbolicSlice_eq_density {X : ℝ} (hX : 0 < X) (w : ℝ) :
    (∫ y in X..(2 * X), (if X < w / y ∧ w / y ≤ 2 * X then 1 / y else 0)) =
      balancedArchDensity X w := by
  have hX_le : X ≤ 2 * X := by linarith
  unfold balancedArchDensity
  by_cases h1 : w ≤ X ^ 2
  · rw [if_pos h1]
    have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc X (2 * X) →
        (if X < w / y ∧ w / y ≤ 2 * X then 1 / y else (0 : ℝ)) = 0 := by
      refine Filter.Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le hX_le] at hy
      have hy_pos : 0 < y := lt_trans hX hy.1
      have hnot : ¬ (X < w / y ∧ w / y ≤ 2 * X) := by
        rintro ⟨hgt, _⟩
        have hwy : X * y < w := (lt_div_iff₀ hy_pos).mp hgt
        nlinarith [hy.1]
      exact if_neg hnot
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  · push_neg at h1
    rw [if_neg (not_le.mpr h1)]
    by_cases h2 : w ≤ 2 * X ^ 2
    · rw [if_pos h2]
      let c : ℝ := w / X
      have hXc : X < c := by dsimp only [c]; rw [lt_div_iff₀ hX]; nlinarith
      have hc2X : c ≤ 2 * X := by dsimp only [c]; rw [div_le_iff₀ hX]; nlinarith
      -- On `(X, c)` the integrand is `1 / y`; on `(c, 2 X]` it is `0`
      let g : ℝ → ℝ := fun y => if X < w / y ∧ w / y ≤ 2 * X then 1 / y else 0
      have hint_inv : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
        intro a b ha hab
        refine (continuousOn_inv₀.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hab]
        intro y hy h0; subst h0; linarith [hy.1]
      have hg_left : (∫ y in X..c, g y) = Real.log (w / X ^ 2) := by
        have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc X c → g y = y⁻¹ := by
          filter_upwards [ae_ne_real c] with y hyc hy
          rw [Set.uIoc_of_le hXc.le] at hy
          have hy_lt_c : y < c := lt_of_le_of_ne hy.2 hyc
          have hy_pos : 0 < y := lt_trans hX hy.1
          have hc1 : X < w / y := by
            rw [lt_div_iff₀ hy_pos]
            have : X * y < X * c := mul_lt_mul_of_pos_left hy_lt_c hX
            have hXc_eq : X * c = w := mul_div_cancel₀ w hX.ne'
            linarith
          have hc2 : w / y ≤ 2 * X := by
            rw [div_le_iff₀ hy_pos]
            nlinarith [hy.1]
          dsimp only [g]
          rw [if_pos ⟨hc1, hc2⟩, one_div]
        rw [intervalIntegral.integral_congr_ae hae]
        have h0_not : (0 : ℝ) ∉ Set.uIcc X c := by
          rw [Set.uIcc_of_le hXc.le]; intro h0; linarith [h0.1]
        rw [integral_inv h0_not]
        congr 1
        dsimp only [c]
        field_simp [hX.ne']
        ring
      have hg_right : (∫ y in c..(2 * X), g y) = 0 := by
        have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc c (2 * X) → g y = 0 := by
          refine Filter.Eventually.of_forall fun y hy => ?_
          rw [Set.uIoc_of_le hc2X] at hy
          have hy_pos : 0 < y := lt_trans (lt_trans hX hXc) hy.1
          have hnot : ¬ (X < w / y ∧ w / y ≤ 2 * X) := by
            rintro ⟨hgt, _⟩
            have hwy : X * y < w := (lt_div_iff₀ hy_pos).mp hgt
            have hXc_eq : X * c = w := mul_div_cancel₀ w hX.ne'
            nlinarith [hy.1]
          dsimp only [g]
          exact if_neg hnot
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
      -- IntervalIntegrable of `g` on `[X, c]` and `[c, 2 X]` by a.e. equality
      have hint_g1 : IntervalIntegrable g volume X c := by
        refine (hint_inv X c hX hXc.le).congr_ae ?_
        filter_upwards [ae_ne_real c] with y hyc hy
        rw [Set.uIoc_of_le hXc.le] at hy
        have hy_lt_c : y < c := lt_of_le_of_ne hy.2 hyc
        have hy_pos : 0 < y := lt_trans hX hy.1
        have hc1 : X < w / y := by
          rw [lt_div_iff₀ hy_pos]
          have : X * y < X * c := mul_lt_mul_of_pos_left hy_lt_c hX
          have hXc_eq : X * c = w := mul_div_cancel₀ w hX.ne'
          linarith
        have hc2 : w / y ≤ 2 * X := by rw [div_le_iff₀ hy_pos]; nlinarith [hy.1]
        dsimp only [g]
        rw [if_pos ⟨hc1, hc2⟩, one_div]
      have hint_g2 : IntervalIntegrable g volume c (2 * X) := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        refine Filter.Eventually.of_forall fun y hy => ?_
        rw [Set.uIoc_of_le hc2X] at hy
        have hy_pos : 0 < y := lt_trans (lt_trans hX hXc) hy.1
        have hnot : ¬ (X < w / y ∧ w / y ≤ 2 * X) := by
          rintro ⟨hgt, _⟩
          have hwy : X * y < w := (lt_div_iff₀ hy_pos).mp hgt
          have hXc_eq : X * c = w := mul_div_cancel₀ w hX.ne'
          nlinarith [hy.1]
        dsimp only [g]
        exact (if_neg hnot).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2,
        hg_left, hg_right, add_zero]
    · push_neg at h2
      rw [if_neg (not_le.mpr h2)]
      by_cases h3 : w < 4 * X ^ 2
      · rw [if_pos h3]
        let c : ℝ := w / (2 * X)
        have hXc : X < c := by dsimp only [c]; rw [lt_div_iff₀ (by positivity)]; nlinarith
        have hc2X : c < 2 * X := by dsimp only [c]; rw [div_lt_iff₀ (by positivity)]; nlinarith
        let g : ℝ → ℝ := fun y => if X < w / y ∧ w / y ≤ 2 * X then 1 / y else 0
        have hint_inv : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b := by
          intro a b ha hab
          refine (continuousOn_inv₀.mono ?_).intervalIntegrable
          rw [Set.uIcc_of_le hab]
          intro y hy h0; subst h0; linarith [hy.1]
        have hg_left : (∫ y in X..c, g y) = 0 := by
          have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc X c → g y = 0 := by
            filter_upwards [ae_ne_real c] with y hyc hy
            rw [Set.uIoc_of_le hXc.le] at hy
            have hy_lt_c : y < c := lt_of_le_of_ne hy.2 hyc
            have hy_pos : 0 < y := lt_trans hX hy.1
            have hnot : ¬ (X < w / y ∧ w / y ≤ 2 * X) := by
              rintro ⟨_, hle⟩
              have hwy : w ≤ 2 * X * y := (div_le_iff₀ hy_pos).mp hle
              have h2Xc : 2 * X * c = w := mul_div_cancel₀ w (by positivity)
              nlinarith
            dsimp only [g]
            exact if_neg hnot
          rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
        have hg_right : (∫ y in c..(2 * X), g y) = Real.log (4 * X ^ 2 / w) := by
          have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc c (2 * X) → g y = y⁻¹ := by
            refine Filter.Eventually.of_forall fun y hy => ?_
            rw [Set.uIoc_of_le hc2X.le] at hy
            have hy_pos : 0 < y := lt_trans (lt_trans hX hXc) hy.1
            have hc1 : X < w / y := by
              rw [lt_div_iff₀ hy_pos]
              nlinarith [hy.2, h3]
            have hc2 : w / y ≤ 2 * X := by
              rw [div_le_iff₀ hy_pos]
              have h2Xc : 2 * X * c = w := mul_div_cancel₀ w (by positivity)
              nlinarith [hy.1]
            dsimp only [g]
            rw [if_pos ⟨hc1, hc2⟩, one_div]
          rw [intervalIntegral.integral_congr_ae hae]
          have h0_not : (0 : ℝ) ∉ Set.uIcc c (2 * X) := by
            rw [Set.uIcc_of_le hc2X.le]; intro h0; linarith [h0.1, hX, hXc]
          rw [integral_inv h0_not]
          congr 1
          dsimp only [c]
          have hw_pos : 0 < w := lt_trans (by positivity) h2
          field_simp [hX.ne', hw_pos.ne']
          ring
        have hint_g1 : IntervalIntegrable g volume X c := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          filter_upwards [ae_ne_real c] with y hyc hy
          rw [Set.uIoc_of_le hXc.le] at hy
          have hy_lt_c : y < c := lt_of_le_of_ne hy.2 hyc
          have hy_pos : 0 < y := lt_trans hX hy.1
          have hnot : ¬ (X < w / y ∧ w / y ≤ 2 * X) := by
            rintro ⟨_, hle⟩
            have hwy : w ≤ 2 * X * y := (div_le_iff₀ hy_pos).mp hle
            have h2Xc : 2 * X * c = w := mul_div_cancel₀ w (by positivity)
            nlinarith
          dsimp only [g]
          exact (if_neg hnot).symm
        have hint_g2 : IntervalIntegrable g volume c (2 * X) := by
          refine (hint_inv c (2 * X) (lt_trans hX hXc) hc2X.le).congr_ae ?_
          refine Filter.Eventually.of_forall fun y hy => ?_
          rw [Set.uIoc_of_le hc2X.le] at hy
          have hy_pos : 0 < y := lt_trans (lt_trans hX hXc) hy.1
          have hc1 : X < w / y := by rw [lt_div_iff₀ hy_pos]; nlinarith [hy.2, h3]
          have hc2 : w / y ≤ 2 * X := by
            rw [div_le_iff₀ hy_pos]
            have h2Xc : 2 * X * c = w := mul_div_cancel₀ w (by positivity)
            nlinarith [hy.1]
          dsimp only [g]
          rw [if_pos ⟨hc1, hc2⟩, one_div]
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2,
          hg_left, hg_right, zero_add]
      · push_neg at h3
        rw [if_neg (not_lt.mpr h3)]
        have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc X (2 * X) →
            (if X < w / y ∧ w / y ≤ 2 * X then 1 / y else (0 : ℝ)) = 0 := by
          filter_upwards [ae_ne_real (2 * X)] with y hy2X hy
          rw [Set.uIoc_of_le hX_le] at hy
          have hy_lt : y < 2 * X := lt_of_le_of_ne hy.2 hy2X
          have hy_pos : 0 < y := lt_trans hX hy.1
          have hnot : ¬ (X < w / y ∧ w / y ≤ 2 * X) := by
            rintro ⟨_, hle⟩
            have hwy : w ≤ 2 * X * y := (div_le_iff₀ hy_pos).mp hle
            nlinarith
          exact if_neg hnot
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- **Hyperbolic Strip Fubini Identity:**
for `X > 0`, `p > 0`, `q > 0`, `R ≥ 0`, `T ∈ ℝ`, and `D = T (q - p)`, the `y`-slice integral
`F_R(y) = ∫_0^R p ρ_X(T - p t) 1_{(D + p y X) / q < T - p t ≤ (D + 2 p y X) / q} dt` satisfies
`(1 / p) ∫_X^{2 X} F_R(y) / y dy = ∫_0^R ρ_X(T - p t) ρ_X(T - q t) dt`. -/
theorem integral_hyperbolicStrip_div_eq_density_overlap
    {X p q R : ℝ} (hX : 0 < X) (hp : 0 < p) (hq : 0 < q) (_hR : 0 ≤ R) (T : ℝ) :
    let D := T * (q - p)
    let FR : ℝ → ℝ := fun y =>
      ∫ t in (0 : ℝ)..R,
        if (D + p * y * X) / q < T - p * t ∧ T - p * t ≤ (D + 2 * p * y * X) / q then
          p * balancedArchDensity X (T - p * t)
        else 0
    (1 / p) * (∫ y in X..(2 * X), FR y / y) =
      ∫ t in (0 : ℝ)..R, balancedArchDensity X (T - p * t) * balancedArchDensity X (T - q * t) := by
  intro D FR
  have hX_le : X ≤ 2 * X := by linarith
  -- Rewrite the strip condition for `y > 0`
  let K : ℝ → ℝ → ℝ := fun y t =>
    balancedArchDensity X (T - p * t) *
      (if X < (T - q * t) / y ∧ (T - q * t) / y ≤ 2 * X then 1 / y else 0)
  have hstrip_iff : ∀ {y : ℝ}, 0 < y → ∀ t : ℝ,
      ((D + p * y * X) / q < T - p * t ∧ T - p * t ≤ (D + 2 * p * y * X) / q) ↔
        (X < (T - q * t) / y ∧ (T - q * t) / y ≤ 2 * X) := by
    intro y hy t
    dsimp only [D]
    rw [div_lt_iff₀ hq, le_div_iff₀ hq, lt_div_iff₀ hy, div_le_iff₀ hy]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor
    · have : p * (X * y) < p * (T - q * t) := by linarith
      exact lt_of_mul_lt_mul_left this hp.le
    · have : p * (T - q * t) ≤ p * (2 * X * y) := by linarith
      exact le_of_mul_le_mul_left this hp
    · nlinarith
    · nlinarith
  have hFR_eq : ∀ y ∈ Set.uIoc X (2 * X),
      (1 / p) * (FR y / y) = ∫ t in (0 : ℝ)..R, K y t := by
    intro y hy
    rw [Set.uIoc_of_le hX_le] at hy
    have hy_pos : 0 < y := lt_trans hX hy.1
    dsimp only [FR]
    rw [div_eq_mul_inv _ y, ← mul_comm y⁻¹, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [K]
    rw [hstrip_iff hy_pos t]
    split_ifs
    · field_simp [hp.ne', hy_pos.ne']
    · ring
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hFR_eq)]
  -- Joint integrability of `Function.uncurry K` on `uIoc X (2 X) ×ˢ uIoc 0 R`
  have hK_meas : Measurable (Function.uncurry K) := by
    have hm_rho : Measurable (fun p0 : ℝ × ℝ => balancedArchDensity X (T - p * p0.2)) :=
      (continuous_balancedArchDensity hX).measurable.comp
        (measurable_const.sub (measurable_const.mul measurable_snd))
    have hm_ratio : Measurable (fun p0 : ℝ × ℝ => (T - q * p0.2) / p0.1) :=
      (measurable_const.sub (measurable_const.mul measurable_snd)).div measurable_fst
    have hm_set : MeasurableSet
        {p0 : ℝ × ℝ | X < (T - q * p0.2) / p0.1 ∧ (T - q * p0.2) / p0.1 ≤ 2 * X} :=
      measurableSet_Ioc.preimage hm_ratio
    exact hm_rho.mul (Measurable.ite hm_set (measurable_const.div measurable_fst) measurable_const)
  have hK_int : Integrable (Function.uncurry K)
      (volume.restrict (Set.uIoc X (2 * X) ×ˢ Set.uIoc 0 R)) := by
    have hfin : volume (Set.uIoc X (2 * X) ×ˢ Set.uIoc 0 R) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    refine MeasureTheory.IntegrableOn.of_bound hfin hK_meas.aestronglyMeasurable
      (Real.log 2 / X) ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p0 hp0
    rcases hp0 with ⟨hy, _⟩
    rw [Set.uIoc_of_le hX_le] at hy
    have hy_pos : 0 < p0.1 := lt_trans hX hy.1
    dsimp only [Function.uncurry, K]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (balancedArchDensity_nonneg hX _)]
    have h1 : balancedArchDensity X (T - p * p0.2) ≤ Real.log 2 :=
      balancedArchDensity_le_log_two hX _
    have h2 : |if X < (T - q * p0.2) / p0.1 ∧ (T - q * p0.2) / p0.1 ≤ 2 * X then
        1 / p0.1 else 0| ≤ 1 / X := by
      split_ifs
      · rw [abs_of_pos (div_pos zero_lt_one hy_pos)]
        exact one_div_le_one_div_of_le hX hy.1.le
      · rw [abs_zero]; positivity
    calc
      balancedArchDensity X (T - p * p0.2) * |if _ then _ else _|
        ≤ Real.log 2 * (1 / X) :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.log_nonneg one_le_two)
      _ = Real.log 2 / X := by ring
  rw [intervalIntegral.integral_integral_swap hK_int]
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [K]
  rw [intervalIntegral.integral_const_mul, integral_inv_hyperbolicSlice_eq_density hX (T - q * t)]

/-! ## §3. Telescoping `K`-Rectangle Hyperbolic Sublevel Bracket -/

/-- Partition grid point `a_k = X + (k * X) / K` (`0 ≤ k ≤ K`) on `[X, 2 X]`. -/
def hyperbolicGridPoint (X K k : ℕ) : ℕ :=
  X + (k * X) / K

/-- Lower `K`-rectangle approximation to `{(m, n) ∈ (X, 2 X]^2 : m n ≤ u}`. -/
def hyperbolicLowerRectUnion (X K u : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range K).biUnion fun k =>
    (Finset.Ioc (hyperbolicGridPoint X K k) (hyperbolicGridPoint X K (k + 1))) ×ˢ
      (Finset.Ioc X (min (2 * X) (u / hyperbolicGridPoint X K (k + 1))))

/-- Upper `K`-rectangle approximation to `{(m, n) ∈ (X, 2 X]^2 : m n ≤ u}`. -/
def hyperbolicUpperRectUnion (X K u : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range K).biUnion fun k =>
    (Finset.Ioc (hyperbolicGridPoint X K k) (hyperbolicGridPoint X K (k + 1))) ×ˢ
      (Finset.Ioc X (min (2 * X) (u / (hyperbolicGridPoint X K k + 1))))

/-- **Telescoping `K`-Rectangle Hyperbolic Sublevel Bracket:**
for `X ≥ 1`, `K ≥ 1`, and `u : ℕ`, `hyperbolicLowerRectUnion X K u` and
`hyperbolicUpperRectUnion X K u` bracket `{(m, n) ∈ (X, 2 X]^2 : m n ≤ u}` with cardinality
difference at most `(X : ℝ)^2 / K + X`. -/
theorem hyperbolicSublevel_subset_and_bracket_diff_le
    {X K : ℕ} (hX : 1 ≤ X) (hK : 1 ≤ K) (u : ℕ) :
    let S := ((Finset.Ioc X (2 * X)) ×ˢ (Finset.Ioc X (2 * X))).filter
      (fun mn : ℕ × ℕ => mn.1 * mn.2 ≤ u)
    hyperbolicLowerRectUnion X K u ⊆ S ∧
      S ⊆ hyperbolicUpperRectUnion X K u ∧
      (((hyperbolicUpperRectUnion X K u).card - (hyperbolicLowerRectUnion X K u).card : ℕ) : ℝ) ≤
        (X : ℝ) ^ 2 / (K : ℝ) + (X : ℝ) := by
  intro S
  have ha_mono : ∀ {i j : ℕ}, i ≤ j → hyperbolicGridPoint X K i ≤ hyperbolicGridPoint X K j := by
    intro i j hij
    unfold hyperbolicGridPoint
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right X hij)) X
  have ha0 : hyperbolicGridPoint X K 0 = X := by
    unfold hyperbolicGridPoint; simp
  have haK : hyperbolicGridPoint X K K = 2 * X := by
    unfold hyperbolicGridPoint
    rw [Nat.mul_div_cancel_left X hK, two_mul]
  -- Pairwise disjointness of the `K` blocks `(a_k, a_{k+1}]`
  have hdisj_Ioc : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k => Finset.Ioc (hyperbolicGridPoint X K k) (hyperbolicGridPoint X K (k + 1))) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun m hmi hmj => ?_
    rcases Finset.mem_Ioc.mp hmi with ⟨hmi1, hmi2⟩
    rcases Finset.mem_Ioc.mp hmj with ⟨hmj1, hmj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : hyperbolicGridPoint X K (i + 1) ≤ hyperbolicGridPoint X K j :=
        ha_mono (Nat.succ_le_of_lt hlt)
      omega
    · have hle : hyperbolicGridPoint X K (j + 1) ≤ hyperbolicGridPoint X K i :=
        ha_mono (Nat.succ_le_of_lt hgt)
      omega
  -- Union of the `K` blocks equals `Ioc X (2 X)`
  have hbiUnion_Ioc :
      (Finset.range K).biUnion
        (fun k => Finset.Ioc (hyperbolicGridPoint X K k) (hyperbolicGridPoint X K (k + 1))) =
        Finset.Ioc X (2 * X) := by
    have hstep : ∀ m ≤ K,
        (Finset.range m).biUnion
          (fun k => Finset.Ioc (hyperbolicGridPoint X K k) (hyperbolicGridPoint X K (k + 1))) =
          Finset.Ioc X (hyperbolicGridPoint X K m) := by
      intro m hm
      induction m with
      | zero => rw [Finset.range_zero, Finset.biUnion_empty, ha0, Finset.Ioc_self]
      | succ j ih =>
        rw [Finset.range_add_one, Finset.biUnion_insert, ih (Nat.le_of_succ_le hm), Finset.union_comm]
        ext x
        simp only [Finset.mem_union, Finset.mem_Ioc]
        have h1 : X ≤ hyperbolicGridPoint X K j := by rw [← ha0]; exact ha_mono (Nat.zero_le j)
        have h2 : hyperbolicGridPoint X K j ≤ hyperbolicGridPoint X K (j + 1) :=
          ha_mono (Nat.le_succ j)
        omega
    rw [hstep K le_rfl, haK]
  have hsub_lower : hyperbolicLowerRectUnion X K u ⊆ S := by
    intro mn hmn
    unfold hyperbolicLowerRectUnion at hmn
    rcases Finset.mem_biUnion.mp hmn with ⟨k, hk, hrect⟩
    rcases Finset.mem_product.mp hrect with ⟨hm, hn⟩
    have hm_box : mn.1 ∈ Finset.Ioc X (2 * X) := by
      rw [← hbiUnion_Ioc]
      exact Finset.mem_biUnion.mpr ⟨k, hk, hm⟩
    rcases Finset.mem_Ioc.mp hm with ⟨_, hm_ub⟩
    rcases Finset.mem_Ioc.mp hn with ⟨hn1, hn2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hm_box, Finset.mem_Ioc.mpr ⟨hn1, hn2.trans (min_le_left _ _)⟩⟩, ?_⟩
    have hn_div : mn.2 ≤ u / hyperbolicGridPoint X K (k + 1) := hn2.trans (min_le_right _ _)
    calc
      mn.1 * mn.2 ≤ hyperbolicGridPoint X K (k + 1) * (u / hyperbolicGridPoint X K (k + 1)) :=
        Nat.mul_le_mul hm_ub hn_div
      _ ≤ u := Nat.mul_div_le u _
  have hsub_upper : S ⊆ hyperbolicUpperRectUnion X K u := by
    intro mn hmn
    rcases Finset.mem_filter.mp hmn with ⟨hbox, hprod⟩
    rcases Finset.mem_product.mp hbox with ⟨hm_box, hn_box⟩
    rw [← hbiUnion_Ioc] at hm_box
    rcases Finset.mem_biUnion.mp hm_box with ⟨k, hk, hm⟩
    rcases Finset.mem_Ioc.mp hm with ⟨hm1, _⟩
    rcases Finset.mem_Ioc.mp hn_box with ⟨hn1, hn2⟩
    unfold hyperbolicUpperRectUnion
    refine Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_product.mpr ⟨hm, Finset.mem_Ioc.mpr ⟨hn1, ?_⟩⟩⟩
    refine le_min hn2 ?_
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    exact (Nat.mul_le_mul_right mn.2 hm1).trans hprod
  refine ⟨hsub_lower, hsub_upper, ?_⟩
  -- Compute exact cardinalities via pairwise disjointness
  have hdisj_low : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k => (Finset.Ioc (hyperbolicGridPoint X K k) (hyperbolicGridPoint X K (k + 1))) ×ˢ
        (Finset.Ioc X (min (2 * X) (u / hyperbolicGridPoint X K (k + 1))))) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun mn h1 h2 =>
      Finset.disjoint_left.mp (hdisj_Ioc hi hj hij) (Finset.mem_product.mp h1).1
        (Finset.mem_product.mp h2).1
  have hdisj_up : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k => (Finset.Ioc (hyperbolicGridPoint X K k) (hyperbolicGridPoint X K (k + 1))) ×ˢ
        (Finset.Ioc X (min (2 * X) (u / (hyperbolicGridPoint X K k + 1))))) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun mn h1 h2 =>
      Finset.disjoint_left.mp (hdisj_Ioc hi hj hij) (Finset.mem_product.mp h1).1
        (Finset.mem_product.mp h2).1
  have hlow_sub_up : hyperbolicLowerRectUnion X K u ⊆ hyperbolicUpperRectUnion X K u :=
    hsub_lower.trans hsub_upper
  have hcard_low : (hyperbolicLowerRectUnion X K u).card =
      ∑ k ∈ Finset.range K,
        (hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k) *
          (min (2 * X) (u / hyperbolicGridPoint X K (k + 1)) - X) := by
    unfold hyperbolicLowerRectUnion
    rw [Finset.card_biUnion hdisj_low]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
  have hcard_up : (hyperbolicUpperRectUnion X K u).card =
      ∑ k ∈ Finset.range K,
        (hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k) *
          (min (2 * X) (u / (hyperbolicGridPoint X K k + 1)) - X) := by
    unfold hyperbolicUpperRectUnion
    rw [Finset.card_biUnion hdisj_up]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
  have hcard_le_low_up : (hyperbolicLowerRectUnion X K u).card ≤ (hyperbolicUpperRectUnion X K u).card :=
    Finset.card_le_card hlow_sub_up
  rw [Nat.cast_sub hcard_le_low_up, hcard_up, hcard_low, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  -- Telescoping height sequence `H(k) := ((min (2 X) (u / a_k) - X : ℕ) : ℝ)`
  let H : ℕ → ℝ := fun k => ((min (2 * X) (u / hyperbolicGridPoint X K k) - X : ℕ) : ℝ)
  have hwidth_le : ∀ k : ℕ,
      ((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k : ℕ) : ℝ) ≤
        (X : ℝ) / (K : ℝ) + 1 := by
    intro k
    have hle : hyperbolicGridPoint X K k ≤ hyperbolicGridPoint X K (k + 1) :=
      ha_mono (Nat.le_succ k)
    rw [Nat.cast_sub hle]
    unfold hyperbolicGridPoint
    push_cast
    have hf1 := _root_.RHTower.natDiv_frac_mem (N := k * X) hK
    have hf2 := _root_.RHTower.natDiv_frac_mem (N := (k + 1) * X) hK
    have hdiff : (((k + 1) * X : ℕ) : ℝ) / (K : ℝ) - ((k * X : ℕ) : ℝ) / (K : ℝ) =
        (X : ℝ) / (K : ℝ) := by
      push_cast
      have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hKR]
      ring
    linarith [hf1.2, hf2.1, hdiff]
  have hterm_le : ∀ k ∈ Finset.range K,
      (((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k) *
          (min (2 * X) (u / (hyperbolicGridPoint X K k + 1)) - X) : ℕ) : ℝ) -
        (((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k) *
          (min (2 * X) (u / hyperbolicGridPoint X K (k + 1)) - X) : ℕ) : ℝ) ≤
        ((X : ℝ) / (K : ℝ) + 1) * (H k - H (k + 1)) := by
    intro k _
    by_cases hzero_w : hyperbolicGridPoint X K (k + 1) ≤ hyperbolicGridPoint X K k
    · have hw0 : hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k = 0 :=
        Nat.sub_eq_zero_of_le hzero_w
      rw [hw0, zero_mul, zero_mul, sub_self]
      have hH_anti : H (k + 1) ≤ H k := by
        dsimp only [H]
        exact_mod_cast Nat.sub_le_sub_right
          (min_le_min_left (2 * X) (Nat.div_le_div_left (ha_mono (Nat.le_succ k))
            (by unfold hyperbolicGridPoint; omega))) X
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hH_anti)
    · push_neg at hzero_w
      have hak1_le : hyperbolicGridPoint X K k + 1 ≤ hyperbolicGridPoint X K (k + 1) := hzero_w
      have hdiv1 : u / (hyperbolicGridPoint X K k + 1) ≤ u / hyperbolicGridPoint X K k :=
        Nat.div_le_div_left (Nat.le_succ _) (by unfold hyperbolicGridPoint; omega)
      have hdiv2 : u / hyperbolicGridPoint X K (k + 1) ≤ u / (hyperbolicGridPoint X K k + 1) :=
        Nat.div_le_div_left hak1_le (Nat.succ_pos _)
      have hh_mid_le_top :
          ((min (2 * X) (u / (hyperbolicGridPoint X K k + 1)) - X : ℕ) : ℝ) ≤ H k := by
        dsimp only [H]
        exact_mod_cast Nat.sub_le_sub_right (min_le_min_left (2 * X) hdiv1) X
      have hh_bot_le_mid :
          H (k + 1) ≤ ((min (2 * X) (u / (hyperbolicGridPoint X K k + 1)) - X : ℕ) : ℝ) := by
        dsimp only [H]
        exact_mod_cast Nat.sub_le_sub_right (min_le_min_left (2 * X) hdiv2) X
      rw [Nat.cast_mul, Nat.cast_mul, ← mul_sub]
      change ((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k : ℕ) : ℝ) *
          (((min (2 * X) (u / (hyperbolicGridPoint X K k + 1)) - X : ℕ) : ℝ) - H (k + 1)) ≤ _
      calc
        ((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k : ℕ) : ℝ) *
            (((min (2 * X) (u / (hyperbolicGridPoint X K k + 1)) - X : ℕ) : ℝ) - H (k + 1))
          ≤ ((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k : ℕ) : ℝ) *
              (H k - H (k + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ ≤ ((X : ℝ) / (K : ℝ) + 1) * (H k - H (k + 1)) :=
            mul_le_mul_of_nonneg_right (hwidth_le k) (by linarith)
  have htel : (∑ k ∈ Finset.range K, (H k - H (k + 1))) = H 0 - H K := by
    have hrec : ∀ m : ℕ, (∑ k ∈ Finset.range m, (H k - H (k + 1))) = H 0 - H m := by
      intro m
      induction m with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; ring
    exact hrec K
  have hH0_le : H 0 ≤ (X : ℝ) := by
    dsimp only [H]
    have : min (2 * X) (u / hyperbolicGridPoint X K 0) - X ≤ X := by omega
    exact_mod_cast this
  have hHK_nn : 0 ≤ H K := Nat.cast_nonneg _
  calc
    ∑ k ∈ Finset.range K,
        ((((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k) *
            (min (2 * X) (u / (hyperbolicGridPoint X K k + 1)) - X) : ℕ) : ℝ) -
          (((hyperbolicGridPoint X K (k + 1) - hyperbolicGridPoint X K k) *
            (min (2 * X) (u / hyperbolicGridPoint X K (k + 1)) - X) : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.range K, ((X : ℝ) / (K : ℝ) + 1) * (H k - H (k + 1)) :=
        Finset.sum_le_sum hterm_le
    _ = ((X : ℝ) / (K : ℝ) + 1) * (H 0 - H K) := by rw [← Finset.mul_sum, htel]
    _ ≤ ((X : ℝ) / (K : ℝ) + 1) * (X : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (X : ℝ) ^ 2 / (K : ℝ) + (X : ℝ) := by ring

/-! ## §4. 1D Bounded-Variation Periodic Completion and 2D Product-Periodic Rectangle Completion -/

/-- Complete 1D period-`L` mean `μ_L(g) = (1 / L) ∑_{r = 0}^{L - 1} g(r)`. -/
def periodicMean1D (L : ℕ) (g : ℕ → ℂ) : ℂ :=
  ((L : ℂ))⁻¹ * ∑ r ∈ Finset.range L, g r

/-- Complete 2D period-`L` product mean `M_L(g) = (1 / L^2) ∑_{i < L} ∑_{j < L} g(i * j)`. -/
def periodicProductMean2D (L : ℕ) (g : ℕ → ℂ) : ℂ :=
  (((L : ℂ) ^ 2))⁻¹ * ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g (i * j)

/-- **Resonant Unbounded-Variation Counterexample:**
at period `L = 2`, `g(r) = (-1)^r` and `w(r) = (-1)^r` satisfy `‖g(r)‖ = 1`, `|w(r)| = 1`,
`periodicMean1D 2 g = 0`, yet `‖∑_{r = 1}^R w(r) g(r) - μ_2(g) ∑_{r = 1}^R w(r)‖ = R` for every
`R : ℕ`. -/
theorem periodic_sup_without_bv_counterexample (R : ℕ) :
    let g : ℕ → ℂ := fun r => (-1 : ℂ) ^ r
    let w : ℕ → ℝ := fun r => (-1 : ℝ) ^ r
    (∀ r : ℕ, g (r + 2) = g r) ∧
      (∀ r : ℕ, ‖g r‖ = 1) ∧
      (∀ r : ℕ, |w r| = 1) ∧
      periodicMean1D 2 g = 0 ∧
      ‖(∑ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ) * g r) -
          periodicMean1D 2 g * (∑ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ))‖ = (R : ℝ) := by
  intro g w
  have hmean : periodicMean1D 2 g = 0 := by
    unfold periodicMean1D
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp only [g]
    norm_num
  refine ⟨?_, ?_, ?_, hmean, ?_⟩
  · intro r; dsimp only [g]; rw [pow_add]; norm_num
  · intro r; dsimp only [g]; rw [norm_pow, norm_neg, norm_one, one_pow]
  · intro r; dsimp only [w]; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [hmean, zero_mul, sub_zero]
    have hterm : ∀ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ) * g r = 1 := by
      intro r _
      dsimp only [w, g]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hlen : R + 1 - 1 = R := by omega
    rw [hlen, Complex.norm_natCast]

private lemma sum_Icc_periodic_centered_eq_rem
    {L : ℕ} (hL : 1 ≤ L) {g : ℕ → ℂ} (hper : ∀ r : ℕ, g (r + L) = g r) (k : ℕ) :
    (∑ r ∈ Finset.Icc 1 k, (g r - periodicMean1D L g)) =
      ∑ r ∈ Finset.Icc 1 (k % L), (g r - periodicMean1D L g) := by
  let h : ℕ → ℂ := fun r => g r - periodicMean1D L g
  change (∑ r ∈ Finset.Icc 1 k, h r) = ∑ r ∈ Finset.Icc 1 (k % L), h r
  -- Every block `Icc (m + 1) (m + L)` sums to `0`
  have hblock_zero : ∀ m : ℕ, (∑ r ∈ Finset.Icc (m + 1) (m + L), h r) = 0 := by
    intro m
    -- Compare `(∑_{j < L} g(m + 1 + j))` with `∑_{j < L} g(j)` by induction on `m + 1`
    have hshift : ∀ s : ℕ, (∑ j ∈ Finset.range L, g (s + j)) = ∑ j ∈ Finset.range L, g j := by
      intro s
      induction s with
      | zero => simp
      | succ t ih =>
        have h1 : (∑ j ∈ Finset.range L, g (t + 1 + j)) + g t =
            g (t + L) + ∑ j ∈ Finset.range L, g (t + j) := by
          have hl : g t + ∑ j ∈ Finset.range L, g (t + 1 + j) =
              ∑ j ∈ Finset.range (L + 1), g (t + j) := by
            rw [Finset.sum_range_succ']
            simp only [add_zero, add_comm (g t)]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by congr 1; omega
          have hr : (∑ j ∈ Finset.range L, g (t + j)) + g (t + L) =
              ∑ j ∈ Finset.range (L + 1), g (t + j) :=
            (Finset.sum_range_succ (fun j => g (t + j)) L).symm
          linear_combination hl - hr
        rw [hper t] at h1
        have h2 : (∑ j ∈ Finset.range L, g (t + 1 + j)) = ∑ j ∈ Finset.range L, g (t + j) := by
          linear_combination h1
        exact h2.trans ih
    have hbij : (∑ r ∈ Finset.Icc (m + 1) (m + L), h r) =
        ∑ j ∈ Finset.range L, h (m + 1 + j) := by
      refine (Finset.sum_bij (fun (j : ℕ) _ => m + 1 + j) ?_ ?_ ?_ ?_).symm
      · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        exact ⟨r - (m + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    dsimp only [h]
    rw [Finset.sum_sub_distrib, hshift (m + 1), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    unfold periodicMean1D
    have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, mul_inv_cancel₀ hLC, one_mul, sub_self]
  -- Write `k = L * (k / L) + k % L` and strip `k / L` blocks of length `L`
  have hstrip : ∀ q r : ℕ,
      (∑ x ∈ Finset.Icc 1 (r + L * q), h x) = ∑ x ∈ Finset.Icc 1 r, h x := by
    intro q r
    induction q with
    | zero => simp
    | succ q' ih =>
      have hsplit : Finset.Icc 1 (r + L * (q' + 1)) =
          Finset.Icc 1 (r + L * q') ∪ Finset.Icc (r + L * q' + 1) (r + L * q' + L) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (r + L * q'))
          (Finset.Icc (r + L * q' + 1) (r + L * q' + L)) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have h1 := (Finset.mem_Icc.mp hx1).2
          have h2 := (Finset.mem_Icc.mp hx2).1
          omega
      rw [hsplit, Finset.sum_union hdisj, hblock_zero (r + L * q'), add_zero, ih]
  have hk_eq : k % L + L * (k / L) = k := by
    rw [add_comm]
    exact Nat.div_add_mod k L
  conv_lhs => rw [← hk_eq]
  exact hstrip (k / L) (k % L)

/-- **1D Bounded-Variation Periodic Completion:**
for `L ≥ 1`, `L`-periodic `g : ℕ → ℂ` with `‖g(r)‖ ≤ B` (`B ≥ 0`), `w : ℕ → ℝ`, and `R ≥ 1`,
`‖∑_{r = 1}^R w(r) g(r) - μ_L(g) ∑_{r = 1}^R w(r)‖`
`≤ 2 B L (|w(R)| + ∑_{r = 1}^{R - 1} |w(r + 1) - w(r)|)`. -/
theorem norm_sum_periodic_bv_sub_mean_le
    {L : ℕ} (hL : 1 ≤ L) {g : ℕ → ℂ} (hper : ∀ r : ℕ, g (r + L) = g r)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ r : ℕ, ‖g r‖ ≤ B)
    (w : ℕ → ℝ) {R : ℕ} (hR : 1 ≤ R) :
    ‖(∑ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ) * g r) -
        periodicMean1D L g * (∑ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ))‖ ≤
      2 * B * (L : ℝ) *
        (|w R| + ∑ r ∈ Finset.Icc 1 (R - 1), |w (r + 1) - w r|) := by
  let h : ℕ → ℂ := fun r => g r - periodicMean1D L g
  let Δ : ℕ → ℂ := fun k => ∑ r ∈ Finset.Icc 1 k, h r
  have hmean_le : ‖periodicMean1D L g‖ ≤ B := by
    unfold periodicMean1D
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ r ∈ Finset.range L, g r‖ ≤ (L : ℝ) * B := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ r ∈ Finset.range L, ‖g r‖ ≤ ∑ _r ∈ Finset.range L, B :=
          Finset.sum_le_sum fun r _ => hg r
        _ = (L : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    calc
      ((L : ℝ))⁻¹ * ‖∑ r ∈ Finset.range L, g r‖
        ≤ ((L : ℝ))⁻¹ * ((L : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B := inv_mul_cancel_left₀ hLR.ne' B
  have hΔ_le : ∀ k : ℕ, ‖Δ k‖ ≤ 2 * B * (L : ℝ) := by
    intro k
    dsimp only [Δ, h]
    rw [sum_Icc_periodic_centered_eq_rem hL hper k]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ r ∈ Finset.Icc 1 (k % L), ‖g r - periodicMean1D L g‖ ≤ 2 * B := by
      intro r _
      have := norm_sub_le (g r) (periodicMean1D L g)
      linarith [hg r, hmean_le]
    have hcard_le : (((Finset.Icc 1 (k % L)).card : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Nat.card_Icc]
      have hmod : k % L < L := Nat.mod_lt k hL
      have : k % L + 1 - 1 ≤ L := by omega
      exact_mod_cast this
    calc
      ∑ r ∈ Finset.Icc 1 (k % L), ‖g r - periodicMean1D L g‖
        ≤ ∑ _r ∈ Finset.Icc 1 (k % L), (2 * B) := Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 (k % L)).card : ℕ) : ℝ) * (2 * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * B * (L : ℝ) := by ring
  -- Summation by parts identity by induction on `m ≥ 1`
  have kabel : ∀ m : ℕ, 1 ≤ m →
      (∑ r ∈ Finset.Icc 1 m, ((w r : ℝ) : ℂ) * h r) =
        ((w m : ℝ) : ℂ) * Δ m +
          ∑ r ∈ Finset.Icc 1 (m - 1), (((w r - w (r + 1) : ℝ) : ℂ)) * Δ r := by
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    clear hm
    induction j with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
        Finset.sum_empty, add_zero, Finset.Icc_self, Finset.sum_singleton]
      dsimp only [Δ]
      rw [Finset.Icc_self, Finset.sum_singleton]
    | succ i ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1 + 1), ih,
        show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 - 1 = i by omega,
        Finset.sum_Icc_succ_top (Nat.succ_pos i)]
      have hΔ_step : Δ (i + 1 + 1) = Δ (i + 1) + h (i + 1 + 1) := by
        dsimp only [Δ]
        exact Finset.sum_Icc_succ_top (by omega)
      rw [hΔ_step]
      push_cast
      ring
  have hlhs_eq :
      (∑ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ) * g r) -
          periodicMean1D L g * (∑ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ)) =
        ∑ r ∈ Finset.Icc 1 R, ((w r : ℝ) : ℂ) * h r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [h]
    ring
  rw [hlhs_eq, kabel R hR]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖((w R : ℝ) : ℂ) * Δ R‖ ≤ 2 * B * (L : ℝ) * |w R| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |w R|]
    exact mul_le_mul_of_nonneg_right (hΔ_le R) (abs_nonneg _)
  have h2 :
      ‖∑ r ∈ Finset.Icc 1 (R - 1), (((w r - w (r + 1) : ℝ) : ℂ)) * Δ r‖ ≤
        2 * B * (L : ℝ) * ∑ r ∈ Finset.Icc 1 (R - 1), |w (r + 1) - w r| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (w r) (w (r + 1)),
      mul_comm |w (r + 1) - w r|]
    exact mul_le_mul_of_nonneg_right (hΔ_le r) (abs_nonneg _)
  linarith

private lemma periodic_nat_mod {L : ℕ} (hL : 1 ≤ L) {g : ℕ → ℂ}
    (hper : ∀ v : ℕ, g (v + L) = g v) (v : ℕ) :
    g v = g (v % L) := by
  have hmul : ∀ q r : ℕ, g (r + L * q) = g r := by
    intro q r
    induction q with
    | zero => simp
    | succ q' ih =>
      rw [show r + L * (q' + 1) = (r + L * q') + L by ring, hper, ih]
  conv_lhs => rw [← Nat.div_add_mod v L, add_comm]
  exact hmul (v / L) (v % L)

private lemma abs_card_Ioc_residue_sub_le
    {a b L : ℕ} (hab : a ≤ b) (hL : 1 ≤ L) (i : ℕ) (hi : i < L) :
    |((((Finset.Ioc a b).filter (fun m => m % L = i)).card : ℕ) : ℝ) -
        ((b - a : ℕ) : ℝ) / (L : ℝ)| ≤ 1 := by
  -- Decompose `(a, b]` into `(a, a + L * q]` (`q = (b - a) / L`, exact count `q`) and tail of length `r < L` (count `0` or `1`)
  let W : ℕ := b - a
  let q : ℕ := W / L
  let r : ℕ := W % L
  have hb_eq : b = a + L * q + r := by
    have hdiv := (Nat.div_add_mod W L).symm
    dsimp only [q, r, W] at *
    omega
  -- Show by induction on `q` that `(Ioc a (a + L * q)).filter (m % L = i)` has cardinality `q`
  have hblock_one : ∀ s : ℕ, ((Finset.Ioc s (s + L)).filter (fun m => m % L = i)).card = 1 := by
    intro s
    -- Unique representative in `(s, s + L]` with `% L = i`:
    let d : ℕ := (i + L - (s + 1) % L) % L
    let m₀ : ℕ := s + 1 + d
    have hd_lt : d < L := Nat.mod_lt _ hL
    have hm₀_mem : m₀ ∈ (Finset.Ioc s (s + L)).filter (fun m => m % L = i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only [m₀, d]
      have hs_mod : (s + 1) % L < L := Nat.mod_lt _ hL
      have hsum_eq : (s + 1) % L + ((i + L - (s + 1) % L) % L) ≡ i [MOD L] := by
        rw [Nat.ModEq]
        have h1 : ((s + 1) % L + (i + L - (s + 1) % L) % L) % L =
            ((s + 1) % L + (i + L - (s + 1) % L)) % L := Nat.add_mod_right _ _
        rw [h1, show (s + 1) % L + (i + L - (s + 1) % L) = i + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have h2 : (s + 1 + (i + L - (s + 1) % L) % L) % L =
          ((s + 1) % L + ((i + L - (s + 1) % L) % L)) % L := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl L)]
      rw [h2]
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using hsum_eq
    rw [Finset.card_eq_one]
    refine ⟨m₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hm₀_mem, fun m hm => ?_⟩⟩
    rcases Finset.mem_filter.mp hm with ⟨hmIoc, hmmod⟩
    rcases Finset.mem_Ioc.mp hmIoc with ⟨hm1, hm2⟩
    rcases Finset.mem_filter.mp hm₀_mem with ⟨hm₀Ioc, hm₀mod⟩
    rcases Finset.mem_Ioc.mp hm₀Ioc with ⟨hm₀1, hm₀2⟩
    -- Both `m` and `m₀` lie in `(s, s + L]` and have the same `% L`, so `L ∣ |m - m₀| < L`
    by_cases hle : m₀ ≤ m
    · have eq1 := (Nat.div_add_mod m L).symm
      have eq2 := (Nat.div_add_mod m₀ L).symm
      rw [hmmod] at eq1
      rw [hm₀mod] at eq2
      have hq_le : m₀ / L ≤ m / L := Nat.div_le_div_right hle
      have hdiff : m - m₀ = L * (m / L - m₀ / L) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hltL : m - m₀ < L := by omega
      have hk_zero : m / L - m₀ / L = 0 := by
        by_contra hk0
        have hk_pos : 1 ≤ m / L - m₀ / L := Nat.pos_of_ne_zero hk0
        have : L * 1 ≤ L * (m / L - m₀ / L) := Nat.mul_le_mul_left L hk_pos
        omega
      rw [hk_zero, mul_zero] at hdiff
      omega
    · push_neg at hle
      have eq1 := (Nat.div_add_mod m L).symm
      have eq2 := (Nat.div_add_mod m₀ L).symm
      rw [hmmod] at eq1
      rw [hm₀mod] at eq2
      have hq_le : m / L ≤ m₀ / L := Nat.div_le_div_right hle.le
      have hdiff : m₀ - m = L * (m₀ / L - m / L) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hltL : m₀ - m < L := by omega
      have hk_zero : m₀ / L - m / L = 0 := by
        by_contra hk0
        have hk_pos : 1 ≤ m₀ / L - m / L := Nat.pos_of_ne_zero hk0
        have : L * 1 ≤ L * (m₀ / L - m / L) := Nat.mul_le_mul_left L hk_pos
        omega
      rw [hk_zero, mul_zero] at hdiff
      omega
  have hfull_q : ∀ k : ℕ,
      ((Finset.Ioc a (a + L * k)).filter (fun m => m % L = i)).card = k := by
    intro k
    induction k with
    | zero => simp
    | succ k' ih =>
      have hsplit : Finset.Ioc a (a + L * (k' + 1)) =
          Finset.Ioc a (a + L * k') ∪ Finset.Ioc (a + L * k') (a + L * k' + L) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc a (a + L * k'))
          (Finset.Ioc (a + L * k') (a + L * k' + L)) :=
        Finset.disjoint_left.mpr fun m h1 h2 => by
          have u1 := (Finset.mem_Ioc.mp h1).2
          have u2 := (Finset.mem_Ioc.mp h2).1
          omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hblock_one (a + L * k')]
  -- Tail `(a + L * q, a + L * q + r]` is a subset of `(a + L * q, a + L * q + L]`, so its count is `≤ 1`
  have hr_lt : r < L := Nat.mod_lt W hL
  have hsplit_b : Finset.Ioc a b =
      Finset.Ioc a (a + L * q) ∪ Finset.Ioc (a + L * q) (a + L * q + r) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_b : Disjoint (Finset.Ioc a (a + L * q)) (Finset.Ioc (a + L * q) (a + L * q + r)) :=
    Finset.disjoint_left.mpr fun m h1 h2 => by
      have u1 := (Finset.mem_Ioc.mp h1).2
      have u2 := (Finset.mem_Ioc.mp h2).1
      omega
  have htail_le_one :
      ((Finset.Ioc (a + L * q) (a + L * q + r)).filter (fun m => m % L = i)).card ≤ 1 := by
    calc
      ((Finset.Ioc (a + L * q) (a + L * q + r)).filter (fun m => m % L = i)).card
        ≤ ((Finset.Ioc (a + L * q) (a + L * q + L)).filter (fun m => m % L = i)).card := by
          refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
          intro m hm
          rcases Finset.mem_Ioc.mp hm with ⟨hm1, hm2⟩
          exact Finset.mem_Ioc.mpr ⟨hm1, by omega⟩
      _ = 1 := hblock_one (a + L * q)
  have hcard_bounds :
      q ≤ ((Finset.Ioc a b).filter (fun m => m % L = i)).card ∧
        ((Finset.Ioc a b).filter (fun m => m % L = i)).card ≤ q + 1 := by
    rw [hsplit_b, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_b), hfull_q q]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left htail_le_one q⟩
  have hq_frac := _root_.RHTower.natDiv_frac_mem (N := W) hL
  change (0 : ℝ) ≤ (W : ℝ) / (L : ℝ) - (q : ℝ) ∧ (W : ℝ) / (L : ℝ) - (q : ℝ) < 1 at hq_frac
  have hc1 : (q : ℝ) ≤ ((((Finset.Ioc a b).filter (fun m => m % L = i)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard_bounds.1
  have hc2 : ((((Finset.Ioc a b).filter (fun m => m % L = i)).card : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hcard_bounds.2
  rw [abs_le]
  dsimp only [W] at hq_frac
  exact ⟨by linarith [hc1, hq_frac.2], by linarith [hc2, hq_frac.1]⟩

/-- **2D Product-Periodic Rectangle Completion:**
for `L ≥ 1`, `L`-periodic `g : ℕ → ℂ` with `‖g(v)‖ ≤ B` (`B ≥ 0`), and integer intervals
`U = (a₁, b₁]`, `V = (a₂, b₂]` (`a₁ ≤ b₁`, `a₂ ≤ b₂`, widths `L_U = b₁ - a₁`, `L_V = b₂ - a₂`),
`‖∑_{m ∈ U} ∑_{n ∈ V} g(m * n) - L_U L_V M_L(g)‖ ≤ B ((L_U + L_V) L + L^2)`. -/
theorem norm_sum_productPeriodic_rect_sub_mean_le
    {L : ℕ} (hL : 1 ≤ L) {g : ℕ → ℂ} (hper : ∀ v : ℕ, g (v + L) = g v)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ v : ℕ, ‖g v‖ ≤ B)
    {a₁ b₁ a₂ b₂ : ℕ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    let LU := b₁ - a₁
    let LV := b₂ - a₂
    ‖(∑ m ∈ Finset.Ioc a₁ b₁, ∑ n ∈ Finset.Ioc a₂ b₂, g (m * n)) -
        (LU : ℂ) * (LV : ℂ) * periodicProductMean2D L g‖ ≤
      B * (((LU : ℝ) + (LV : ℝ)) * (L : ℝ) + (L : ℝ) ^ 2) := by
  intro LU LV
  let cU : ℕ → ℕ := fun i => ((Finset.Ioc a₁ b₁).filter (fun m => m % L = i)).card
  let cV : ℕ → ℕ := fun j => ((Finset.Ioc a₂ b₂).filter (fun n => n % L = j)).card
  -- Group `∑_{m ∈ U} ∑_{n ∈ V} g(m * n)` by residue classes `(i, j) ∈ (range L)^2`
  have hgroup :
      (∑ m ∈ Finset.Ioc a₁ b₁, ∑ n ∈ Finset.Ioc a₂ b₂, g (m * n)) =
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, ((cU i : ℂ) * (cV j : ℂ)) * g (i * j) := by
    have hg_mod : ∀ m n : ℕ, g (m * n) = g ((m % L) * (n % L)) := by
      intro m n
      rw [periodic_nat_mod hL hper (m * n), periodic_nat_mod hL hper ((m % L) * (n % L)),
        Nat.mul_mod]
      simp [Nat.mod_mod_of_dvd _ (dvd_refl L)]
    simp_rw [hg_mod]
    have hpartU : ∀ f : ℕ → ℂ,
        (∑ m ∈ Finset.Ioc a₁ b₁, f (m % L)) = ∑ i ∈ Finset.range L, (cU i : ℂ) * f i := by
      intro f
      have h1 : (∑ m ∈ Finset.Ioc a₁ b₁, f (m % L)) =
          ∑ m ∈ Finset.Ioc a₁ b₁, ∑ i ∈ Finset.range L, if m % L = i then f i else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_ite_eq' (Finset.range L) (m % L) f,
          if_pos (Finset.mem_range.mpr (Nat.mod_lt m hL))]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpartV : ∀ i : ℕ,
        (∑ n ∈ Finset.Ioc a₂ b₂, g (i * (n % L))) = ∑ j ∈ Finset.range L, (cV j : ℂ) * g (i * j) := by
      intro i
      have h1 : (∑ n ∈ Finset.Ioc a₂ b₂, g (i * (n % L))) =
          ∑ n ∈ Finset.Ioc a₂ b₂, ∑ j ∈ Finset.range L, if n % L = j then g (i * j) else 0 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_ite_eq' (Finset.range L) (n % L) (fun j => g (i * j)),
          if_pos (Finset.mem_range.mpr (Nat.mod_lt n hL))]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hpartV]
    rw [hpartU (fun i => ∑ j ∈ Finset.range L, (cV j : ℂ) * g (i * j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hgroup]
  unfold periodicProductMean2D
  have hmain_rew :
      (LU : ℂ) * (LV : ℂ) * ((((L : ℂ) ^ 2))⁻¹ *
          ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, g (i * j)) =
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          ((((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) : ℝ) : ℂ) * g (i * j) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hmain_rew, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hper_ij : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      ‖((cU i : ℂ) * (cV j : ℂ)) * g (i * j) -
          ((((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) : ℝ) : ℂ) * g (i * j)‖ ≤
        B * ((LV : ℝ) / (L : ℝ) + (LU : ℝ) / (L : ℝ) + 1) := by
    intro i hi j hj
    rw [← sub_mul, norm_mul]
    have hcast :
        ((cU i : ℂ) * (cV j : ℂ)) - ((((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) : ℝ) : ℂ) =
          ((((cU i : ℝ) * (cV j : ℝ) - ((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    let eU : ℝ := (cU i : ℝ) - (LU : ℝ) / (L : ℝ)
    let eV : ℝ := (cV j : ℝ) - (LV : ℝ) / (L : ℝ)
    have heU : |eU| ≤ 1 := abs_card_Ioc_residue_sub_le hab₁ hL i (Finset.mem_range.mp hi)
    have heV : |eV| ≤ 1 := abs_card_Ioc_residue_sub_le hab₂ hL j (Finset.mem_range.mp hj)
    have hid :
        (cU i : ℝ) * (cV j : ℝ) - ((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) =
          eU * ((LV : ℝ) / (L : ℝ)) + ((LU : ℝ) / (L : ℝ)) * eV + eU * eV := by
      dsimp only [eU, eV]
      field_simp [hLR_pos.ne']
      ring
    have herr :
        |(cU i : ℝ) * (cV j : ℝ) - ((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2)| ≤
          (LV : ℝ) / (L : ℝ) + (LU : ℝ) / (L : ℝ) + 1 := by
      rw [hid]
      have htri1 := abs_add_le (eU * ((LV : ℝ) / (L : ℝ)) + ((LU : ℝ) / (L : ℝ)) * eV) (eU * eV)
      have htri2 := abs_add_le (eU * ((LV : ℝ) / (L : ℝ))) (((LU : ℝ) / (L : ℝ)) * eV)
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (LV : ℝ) / (L : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (LU : ℝ) / (L : ℝ))] at htri1 htri2
      have hm1 : |eU| * ((LV : ℝ) / (L : ℝ)) ≤ 1 * ((LV : ℝ) / (L : ℝ)) :=
        mul_le_mul_of_nonneg_right heU (by positivity)
      have hm2 : ((LU : ℝ) / (L : ℝ)) * |eV| ≤ ((LU : ℝ) / (L : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left heV (by positivity)
      have hm3 : |eU| * |eV| ≤ 1 * 1 :=
        mul_le_mul heU heV (abs_nonneg _) zero_le_one
      linarith
    calc
      |(cU i : ℝ) * (cV j : ℝ) - ((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2)| * ‖g (i * j)‖
        ≤ ((LV : ℝ) / (L : ℝ) + (LU : ℝ) / (L : ℝ) + 1) * B :=
          mul_le_mul herr (hg (i * j)) (norm_nonneg _) (by positivity)
      _ = B * ((LV : ℝ) / (L : ℝ) + (LU : ℝ) / (L : ℝ) + 1) := mul_comm _ _
  calc
    ‖∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        (((cU i : ℂ) * (cV j : ℂ)) * g (i * j) -
          ((((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) : ℝ) : ℂ) * g (i * j))‖
      ≤ ∑ i ∈ Finset.range L,
          ‖∑ j ∈ Finset.range L,
            (((cU i : ℂ) * (cV j : ℂ)) * g (i * j) -
              ((((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) : ℝ) : ℂ) * g (i * j))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
          ‖((cU i : ℂ) * (cV j : ℂ)) * g (i * j) -
            ((((LU : ℝ) * (LV : ℝ)) / ((L : ℝ) ^ 2) : ℝ) : ℂ) * g (i * j)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range L, ∑ _j ∈ Finset.range L,
          B * ((LV : ℝ) / (L : ℝ) + (LU : ℝ) / (L : ℝ) + 1) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hper_ij i hi j hj
    _ = (L : ℝ) ^ 2 * (B * ((LV : ℝ) / (L : ℝ) + (LU : ℝ) / (L : ℝ) + 1)) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq, mul_assoc]
    _ = B * (((LU : ℝ) + (LV : ℝ)) * (L : ℝ) + (L : ℝ) ^ 2) := by
        field_simp [hLR_pos.ne']
        ring

#print axioms balancedProductCount_mul_eq_zero_of_four_mul_le
#print axioms dilatedProductDensity_mul_eq_zero_of_four_mul_le
#print axioms hasDerivAt_hyperbolicSublevelArea
#print axioms hyperbolicSublevelArea_sub_eq_integral_density
#print axioms integral_inv_hyperbolicSlice_eq_density
#print axioms integral_hyperbolicStrip_div_eq_density_overlap
#print axioms hyperbolicSublevel_subset_and_bracket_diff_le
#print axioms periodic_sup_without_bv_counterexample
#print axioms norm_sum_periodic_bv_sub_mean_le
#print axioms norm_sum_productPeriodic_rect_sub_mean_le

end
end GaloisForLFunctions.Goldbach.Dilation