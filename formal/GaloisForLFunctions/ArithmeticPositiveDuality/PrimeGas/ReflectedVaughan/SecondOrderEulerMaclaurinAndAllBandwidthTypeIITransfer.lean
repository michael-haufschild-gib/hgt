import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.KuzminLandauTypeIDecouplingAndFullModeGrowingClockTransfer
import GaloisForLFunctions.HTGeometry.EulerMaclaurinSecondOrder
import GaloisForLFunctions.HTGeometry.MontgomeryVaughanIntervalMeanSquare
import GaloisForLFunctions.RHTower.Sieve.DivisorSquareMoment

/-!
# Second-Order Trapezoidal Euler–Maclaurin Type-I Decoupling, Fixed-Cutoff Super-Square-Root Over-Height Saving, and Unrestricted All-Bandwidth Type-II Transfer

This module upgrades complex-mode jet-cleared Vaughan Type-I decoupling from first-order rectangle
comparison to second-order periodic-Bernoulli trapezoidal Euler–Maclaurin across every divisor
fiber, crosses the quadratic frequency remainder with over-height Kuzmin–Landau at
`|ω|_* = (X / (U V))^{2/3}`, and closes the high-frequency wing above `|ω| > (π / 24) · X / (U V)`
via interval Montgomery–Vaughan and `sum_card_divisors_sq_le`:

1. **Second-order trapezoidal Euler–Maclaurin Type-I decoupling across all `ω ∈ ℝ`
   (`norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_em2`)**:
   - Eliminates all `|ω|`-dependence from endpoint integral discrepancies and trapezoidal boundary
     terms, proving
     `‖jetClearedDyadicTypeIMode U V (2σ + iω) X - dyadicSmoothMode (2σ + iω) X‖ ≤ C_EM2 log(4 X) (U V X^{-2σ} + (1 + ω²) (U V)² X^{-1 - 2σ})`
     for all `0 < σ < 1 / 2`, `ω ∈ ℝ`, and `U, V ≥ 1` with `32 U V ≤ X`.

2. **Cubic crossover `|ω|_* = (X / (U V))^{2/3}` uniform over-height bound and fixed-cutoff
   super-square-root (`α = 1 / 2`) Type-I vanishing
   (`norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_em2`,
   `zetaFree_uniform_overHeight_typeI_tendsto_zero_em2`,
   `zetaFree_uniform_overHeight_typeI_superSqrt_fixedNinthCutoff`)**:
   - Across **all** `|ω| ≤ (π / 24) · X / (U V)` (including `ω = 0`), the Type-I error is bounded
     uniformly by `C_{hyb,2} (log(4 X))³ X^{1/3 - 2σ} (U V)^{2/3}`, widening the unconditional
     (`ζ`-free) uniform power-saving cone `o(X^{1 - 2σ - α})` from `u + v < 1 - 2α` to
     `u + v < 1 - (3 / 2) α` (valid all the way to `α < 2 / 3`, strictly past `α = 1 / 2`).
   - At the **fixed `α`-independent universal cutoffs** `U_X = V_X = max 1 ⌊X^{1/9}⌋₊`, the
     exponent `1 / 3 + 4 / 27 = 13 / 27 = 1 / 2 - 1 / 54 < 1 / 2` strictly beats the critical-line
     square-root threshold `α = 1 / 2` across all `|ω| ≤ (π / 24) · X / (U_X V_X)`.

3. **All-height (`∀ T > 0`) Montgomery–Vaughan Type-I energy bound and unrestricted growing-clock
   vanishing (`integral_normSq_jetClearedDyadicTypeIMode_le_allHeight`,
   `zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_em2`)**:
   - Combining `ArithmeticFunction.vonMangoldt_mul_zeta`, `sum_card_divisors_sq_le`, and
     `interval_integral_normSq_expSum_le` bounds `∫_{-T}^T ‖jetClearedDyadicTypeIMode‖² dt` by
     `C_MV (log(4 X))⁵ (T + X) X^{1 - 4σ}` for all `T > 0`, proving `ζ`-free Type-I growing-clock
     mean-square vanishing across `θ ∈ [0, 1 - (u + v)) ∪ (2α, ∞)` (which equals the **entire
     half-line `θ ∈ [0, ∞)`** whenever `u + v < 1 - 2α`).

4. **All-bandwidth `θ ∈ [0, ∞)` full-mode `↔` Type-II equivalence and fixed `X^{1/9}` universal
   cutoff all-strip `IsRuler`
   (`fullDyadicVonMangoldt_allBandwidth_growingClockMeanSq_iff_typeII`,
   `fixedNinthCutoff_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII`,
   `isRuler_fixedNinthCutoff_polylogGrowingClockL2TypeIIReading`,
   `rh_iff_fixedNinthCutoff_polylogGrowingClockL2TypeII`)**:
   - Removes the finite bandwidth cap `θ < (1 + 4α) / 3` completely along `u = v = (1 - 2α) / 3`,
     establishes fixed-cutoff (`X^{1/9}`) full-mode `↔` Type-II equivalence across all
     `0 ≤ α ≤ 1 / 2` and `0 ≤ θ < 7 / 9`, and proves that the fixed-cutoff (`X^{1/9}`)
     polylogarithmic growing-clock pure Type-II reading is an exact `IsRuler` for `zetaZeroWidth`
     across the entire half-open critical strip `[0, 1 / 2)`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped BigOperators Topology ComplexConjugate

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Second-Order Periodic-Bernoulli Trapezoidal Euler–Maclaurin on Divisor Fibers -/

private lemma ofReal_mul_cpow_em2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    ← Complex.exp_add]
  congr 1; ring

private lemma ofReal_div_cpow_em2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← ofReal_mul_cpow_em2 hq hy z, div_mul_cancel₀ x hy.ne']

private lemma two_cpow_one_sub_sub_one_ne_zero_em2 {s : ℂ} (hs : s.re < 1) :
    (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := by
  intro h
  have heq : (2 : ℂ) ^ (1 - s) = 1 := sub_eq_zero.mp h
  have hn := congrArg norm heq
  rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re] at hn
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow one_lt_two (by linarith only [hs])
  linarith only [hn, hgt]

private lemma fibreStart_bounds_em2 {Y k : ℕ} (hk : 1 ≤ k) (hkY : k ≤ Y) :
    let M := (Y - 1) / k + 1
    1 ≤ M ∧ (Y : ℝ) / (k : ℝ) ≤ (M : ℝ) ∧ (M : ℝ) ≤ (Y : ℝ) / (k : ℝ) + 1 := by
  intro M
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hY1 : 1 ≤ Y := le_trans hk hkY
  refine ⟨Nat.le_add_left 1 _, ?_, ?_⟩
  · rw [div_le_iff₀ hk_pos]
    have hdiv_mod := Nat.div_add_mod (Y - 1) k
    have hmod_lt : (Y - 1) % k < k := Nat.mod_lt (Y - 1) hk
    have hnat : Y ≤ ((Y - 1) / k + 1) * k := by
      have : Y - 1 + 1 ≤ k * ((Y - 1) / k) + k := by omega
      rw [Nat.sub_add_cancel hY1] at this
      nlinarith
    exact_mod_cast hnat
  · have hle_nat : ((Y - 1) / k) * k ≤ Y - 1 := Nat.div_mul_le_self (Y - 1) k
    have hle_r : (((Y - 1) / k : ℕ) : ℝ) * (k : ℝ) ≤ (Y : ℝ) := by
      have h1 : ((((Y - 1) / k) * k : ℕ) : ℝ) ≤ ((Y - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      have h2 : ((Y - 1 : ℕ) : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr (Nat.sub_le Y 1)
      push_cast at h1
      exact h1.trans h2
    have hq : (((Y - 1) / k : ℕ) : ℝ) ≤ (Y : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hle_r
    dsimp only [M]
    push_cast
    linarith

private lemma hasDerivAt_ofReal_cpow_const_pos_em2 {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const hmem
  have hcomp := hout.comp x hb
  have hfun : (fun y : ℝ => (y : ℂ) ^ c) = (fun z : ℂ => z ^ c) ∘ Complex.ofReal := rfl
  rw [hfun]
  exact hcomp.congr_deriv (by ring)

private lemma continuousOn_ofReal_cpow_Ici_pos_em2 (w : ℂ) {A : ℝ} (hA : 0 < A) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ w) (Set.Ici A) := fun u hu =>
  (Complex.continuousAt_ofReal_cpow_const u w
    (Or.inr (lt_of_lt_of_le hA hu).ne')).continuousWithinAt

private lemma continuousOn_ofReal_log_Ici_pos_em2 {A : ℝ} (hA : 0 < A) :
    ContinuousOn (fun u : ℝ => (Real.log u : ℂ)) (Set.Ici A) := fun _ hu =>
  (Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_log (lt_of_lt_of_le hA hu).ne')).continuousWithinAt

/-- Shifted half-open `[M₁, M₂)` second-order periodic-Bernoulli Euler–Maclaurin identity:
`∑_{M₁ ≤ m < M₂} f(m) - ∫_{M₁}^{M₂} f(u) du = (f(M₁) - f(M₂)) / 2 - ∫_0^{M₂ - M₁} P₂(y) f''(y + M₁) dy`. -/
private lemma sum_Ico_sub_integral_eq_em2 {M₁ M₂ : ℕ} (h12 : M₁ ≤ M₂)
    {f f' f'' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Ici (M₁ : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ici (M₁ : ℝ), HasDerivAt f' (f'' x) x)
    (hf''c : ContinuousOn f'' (Set.Ici (M₁ : ℝ))) :
    (∑ m ∈ Finset.Ico M₁ M₂, f (m : ℝ)) - (∫ u in (M₁ : ℝ)..(M₂ : ℝ), f u) =
      (f (M₁ : ℝ) - f (M₂ : ℝ)) / 2 -
        ∫ y in (0 : ℝ)..((M₂ - M₁ : ℕ) : ℝ),
          ((GaloisForLFunctions.HTGeometry.bernoulliHalfPer y : ℝ) : ℂ) *
            f'' (y + (M₁ : ℝ)) := by
  let g : ℝ → ℂ := fun y => f (y + (M₁ : ℝ))
  let g' : ℝ → ℂ := fun y => f' (y + (M₁ : ℝ))
  let g'' : ℝ → ℂ := fun y => f'' (y + (M₁ : ℝ))
  have hmem_shift : ∀ y ∈ Set.Ici (0 : ℝ), y + (M₁ : ℝ) ∈ Set.Ici (M₁ : ℝ) := by
    intro y hy
    change (M₁ : ℝ) ≤ y + (M₁ : ℝ)
    have hy0 : 0 ≤ y := hy
    linarith
  have hg : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' y) y := fun y hy =>
    (hf (y + (M₁ : ℝ)) (hmem_shift y hy)).comp_add_const y (M₁ : ℝ)
  have hg' : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt g' (g'' y) y := fun y hy =>
    (hf' (y + (M₁ : ℝ)) (hmem_shift y hy)).comp_add_const y (M₁ : ℝ)
  have hg''c : ContinuousOn g'' (Set.Ici (0 : ℝ)) :=
    hf''c.comp (continuous_id.add continuous_const).continuousOn hmem_shift
  have hem := GaloisForLFunctions.HTGeometry.euler_maclaurin_second_order (M₂ - M₁) hg hg' hg''c
  have hN_add : ((M₂ - M₁ : ℕ) : ℝ) + (M₁ : ℝ) = (M₂ : ℝ) := by
    rw [Nat.cast_sub h12]; ring
  have hlhs : (∑ m ∈ Finset.range ((M₂ - M₁) + 1), g (m : ℝ)) =
      (∑ m ∈ Finset.Ico M₁ M₂, f (m : ℝ)) + f (M₂ : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]
      push_cast; ring_nf
    · dsimp only [g]; rw [hN_add]
  have hint : (∫ y in (0 : ℝ)..((M₂ - M₁ : ℕ) : ℝ), g y) =
      ∫ u in (M₁ : ℝ)..(M₂ : ℝ), f u := by
    dsimp only [g]
    rw [intervalIntegral.integral_comp_add_right f (M₁ : ℝ), zero_add, hN_add]
  have hbdry : (g 0 + g ((M₂ - M₁ : ℕ) : ℝ)) / 2 = (f (M₁ : ℝ) + f (M₂ : ℝ)) / 2 := by
    dsimp only [g]; rw [zero_add, hN_add]
  rw [hlhs, hint, hbdry] at hem
  dsimp only [g''] at hem
  linear_combination hem

/-- Second-order Euler–Maclaurin approximation on a plain power divisor fiber `m^{-s}` (`1 ≤ b ≤ X`):
replaces the linear `‖s‖ X^{-2σ}` rectangle error with `3 X^{-2σ} + (1 + ω²) b X^{-1 - 2σ}`. -/
private lemma fiber_cpow_sum_approx_em2 {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X b : ℕ} (hb1 : 1 ≤ b) (hbX : b ≤ X) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / b + 1
    let M₂ := (2 * X - 1) / b + 1
    ‖(b : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)‖ ≤
      3 * (X : ℝ) ^ (-(2 * σ)) + (1 + ω ^ 2) * (b : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)) := by
  intro s M₁ M₂
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have hX1 : 1 ≤ X := le_trans hb1 hbX
  have hb2X : b ≤ 2 * X := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  obtain ⟨hM1_ge1, hM1_lo, _⟩ := fibreStart_bounds_em2 hb1 hbX
  obtain ⟨_, hM2_lo, hM2_hi⟩ := fibreStart_bounds_em2 hb1 hb2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_ge1
  have hXb_ge1 : (1 : ℝ) ≤ (X : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr (by exact_mod_cast hbX)
  have hXb_pos : (0 : ℝ) < (X : ℝ) / (b : ℝ) := lt_of_lt_of_le zero_lt_one hXb_ge1
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
  let f' : ℝ → ℂ := fun u => (-s) * (u : ℂ) ^ (-s - 1)
  let f'' : ℝ → ℂ := fun u => ((-s) * (-s - 1)) * (u : ℂ) ^ (-s - 2)
  have hf_d : ∀ u ∈ Set.Ici (M₁ : ℝ), HasDerivAt f (f' u) u := fun u hu =>
    hasDerivAt_ofReal_cpow_const_pos_em2 (lt_of_lt_of_le hM1_pos hu)
  have hf'_d : ∀ u ∈ Set.Ici (M₁ : ℝ), HasDerivAt f' (f'' u) u := fun u hu => by
    have hu0 : 0 < u := lt_of_lt_of_le hM1_pos hu
    refine ((hasDerivAt_ofReal_cpow_const_pos_em2 (c := -s - 1) hu0).const_mul (-s)).congr_deriv ?_
    dsimp only [f'']
    rw [show -s - 1 - 1 = -s - 2 by ring]; ring
  have hf''_c : ContinuousOn f'' (Set.Ici (M₁ : ℝ)) :=
    continuousOn_const.mul (continuousOn_ofReal_cpow_Ici_pos_em2 (-s - 2) hM1_pos)
  have hcont_f : ∀ A B : ℝ, 1 ≤ A → A ≤ B → IntervalIntegrable f volume A B := fun A B hA hAB =>
    ((continuousOn_ofReal_cpow_Ici_pos_em2 (-s) (lt_of_lt_of_le zero_lt_one hA)).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hAB
  -- 1. Second-order Euler–Maclaurin bound on `(∑_{M₁ ≤ m < M₂} m^{-s}) - ∫_{M₁}^{M₂} u^{-s} du`:
  have hstep_em2 :
      ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), f u‖ ≤
        ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) +
          (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(1 + 2 * σ)) := by
    have hem := sum_Ico_sub_integral_eq_em2 hM12 hf_d hf'_d hf''_c
    dsimp only [f] at hem ⊢
    simp only [Complex.ofReal_natCast] at hem
    rw [hem]
    have hM1_rpow : (M₁ : ℝ) ^ (-(2 * σ)) ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) :=
      Real.rpow_le_rpow_of_nonpos hXb_pos hM1_lo (by linarith)
    have hM2_ge : (X : ℝ) / (b : ℝ) ≤ (M₂ : ℝ) :=
      hM1_lo.trans (by exact_mod_cast hM12)
    have hM2_rpow : (M₂ : ℝ) ^ (-(2 * σ)) ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) :=
      Real.rpow_le_rpow_of_nonpos hXb_pos hM2_ge (by linarith)
    have hbdry : ‖((M₁ : ℂ) ^ (-s) - (M₂ : ℂ) ^ (-s)) / 2‖ ≤
        ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by
      rw [norm_div, Complex.norm_ofNat]
      have ht := norm_sub_le ((M₁ : ℂ) ^ (-s)) ((M₂ : ℂ) ^ (-s))
      have hn1 : ‖(M₁ : ℂ) ^ (-s)‖ = (M₁ : ℝ) ^ (-(2 * σ)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM1_pos,
          Complex.neg_re, hs_re]
      have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := lt_of_lt_of_le hXb_pos hM2_ge
      have hn2 : ‖(M₂ : ℂ) ^ (-s)‖ = (M₂ : ℝ) ^ (-(2 * σ)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM2_pos,
          Complex.neg_re, hs_re]
      rw [hn1, hn2] at ht
      linarith
    have hs_norm : ‖-s‖ ≤ 1 + |ω| := by
      rw [norm_neg]
      have ht := norm_add_le ((2 * σ : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
      dsimp only [s]; linarith
    have hs1_norm : ‖-s - 1‖ ≤ 2 * (1 + |ω|) := by
      have hrew : -s - 1 = -(((2 * σ + 1 : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
        dsimp only [s]; push_cast; ring
      rw [hrew, norm_neg]
      have ht := norm_add_le ((2 * σ + 1 : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
      linarith [abs_nonneg ω]
    have hss1_le : ‖(-s) * (-s - 1)‖ ≤ 4 * (1 + ω ^ 2) := by
      rw [norm_mul]
      have hm := mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)
      have hsq : (1 + |ω|) ^ 2 ≤ 2 * (1 + ω ^ 2) := by
        have h1 : |ω| ^ 2 = ω ^ 2 := sq_abs ω
        have h2 : 0 ≤ (1 - |ω|) ^ 2 := sq_nonneg _
        linarith
      nlinarith
    set N : ℕ := M₂ - M₁
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN_le : (N : ℝ) ≤ 2 * ((X : ℝ) / (b : ℝ)) := by
      have hsub : (N : ℝ) = (M₂ : ℝ) - (M₁ : ℝ) := Nat.cast_sub hM12
      have h2Xb : ((2 * X : ℕ) : ℝ) / (b : ℝ) = 2 * ((X : ℝ) / (b : ℝ)) := by
        push_cast; ring
      linarith [hM2_hi, hM1_lo, hXb_ge1, h2Xb]
    have hpt_rem : ∀ y ∈ Set.uIoc (0 : ℝ) (N : ℝ),
        ‖((GaloisForLFunctions.HTGeometry.bernoulliHalfPer y : ℝ) : ℂ) *
            f'' (y + (M₁ : ℝ))‖ ≤
          (1 / 2 : ℝ) * (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ) - 2) := by
      intro y hy
      rw [Set.uIoc_of_le hN0] at hy
      have hu_ge : (X : ℝ) / (b : ℝ) ≤ y + (M₁ : ℝ) := by linarith [hy.1]
      have hu_pos : 0 < y + (M₁ : ℝ) := lt_of_lt_of_le hXb_pos hu_ge
      dsimp only [f'']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
        show (-s - 2).re = -(2 * σ) - 2 by simp [s]]
      have hbern := GaloisForLFunctions.HTGeometry.abs_bernoulliHalfPer_le y
      have hrpow_le : (y + (M₁ : ℝ)) ^ (-(2 * σ) - 2) ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ) - 2) :=
        Real.rpow_le_rpow_of_nonpos hXb_pos hu_ge (by linarith)
      calc |GaloisForLFunctions.HTGeometry.bernoulliHalfPer y| *
              (‖(-s) * (-s - 1)‖ * (y + (M₁ : ℝ)) ^ (-(2 * σ) - 2))
          ≤ (1 / 8 : ℝ) * ((4 * (1 + ω ^ 2)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ) - 2)) :=
            mul_le_mul hbern (mul_le_mul hss1_le hrpow_le (by positivity) (by positivity))
              (by positivity) (by norm_num)
        _ = (1 / 2 : ℝ) * (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ) - 2) := by ring
    have hint_rem := intervalIntegral.norm_integral_le_of_norm_le_const hpt_rem
    rw [sub_zero, abs_of_nonneg hN0] at hint_rem
    have hrem_bd :
        ‖∫ y in (0 : ℝ)..(N : ℝ),
            ((GaloisForLFunctions.HTGeometry.bernoulliHalfPer y : ℝ) : ℂ) *
              f'' (y + (M₁ : ℝ))‖ ≤
          (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(1 + 2 * σ)) := by
      refine hint_rem.trans ?_
      calc (1 / 2 : ℝ) * (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ) - 2) * (N : ℝ)
          ≤ (1 / 2 : ℝ) * (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ) - 2) *
              (2 * ((X : ℝ) / (b : ℝ))) :=
            mul_le_mul_of_nonneg_left hN_le (by positivity)
        _ = (1 + ω ^ 2) *
              (((X : ℝ) / (b : ℝ)) ^ (-(2 * σ) - 2) * (((X : ℝ) / (b : ℝ)) ^ (1 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(1 + 2 * σ)) := by
            rw [← Real.rpow_add hXb_pos]; congr 2; ring
    exact (norm_sub_le _ _).trans (add_le_add hbdry hrem_bd)
  -- 2. Endpoint integral discrepancies on `[X / b, M₁]` and `[2 X / b, M₂]`:
  have hend_bound : ∀ (Y : ℕ), X ≤ Y →
      let M := (Y - 1) / b + 1
      ‖∫ u in ((Y : ℝ) / (b : ℝ))..(M : ℝ), (u : ℂ) ^ (-s)‖ ≤
        ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by
    intro Y hXY M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds_em2 hb1 (le_trans hbX hXY)
    have hYb_ge : (X : ℝ) / (b : ℝ) ≤ (Y : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hXY) hb_pos.le
    have hf_u : ∀ u ∈ Set.uIoc ((Y : ℝ) / (b : ℝ)) (M : ℝ),
        ‖(u : ℂ) ^ (-s)‖ ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := fun u hu => by
      rw [Set.uIoc_of_le hM_lo] at hu
      have hu_ge : (X : ℝ) / (b : ℝ) ≤ u := hYb_ge.trans hu.1.le
      have hu0 : 0 < u := lt_of_lt_of_le hXb_pos hu_ge
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
      exact Real.rpow_le_rpow_of_nonpos hXb_pos hu_ge (by linarith)
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const hf_u
    rw [abs_of_nonneg (sub_nonneg.mpr hM_lo)] at hm
    calc ‖∫ u in ((Y : ℝ) / (b : ℝ))..(M : ℝ), (u : ℂ) ^ (-s)‖
        ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) * ((M : ℝ) - (Y : ℝ) / (b : ℝ)) := hm
      _ ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := mul_one _
  have hle_2 : (X : ℝ) / (b : ℝ) ≤ (2 * X : ℝ) / (b : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hb_pos.le
  have hint_exact : (b : ℂ) ^ (-s) *
        (∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) =
      CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) := by
    have hd_prim : ∀ u ∈ Set.uIcc ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hXb_pos hu.1
      have hd := (hasDerivAt_ofReal_cpow_const_pos_em2 (c := 1 - s) hu0).div_const (1 - s)
      refine hd.congr_deriv ?_
      rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
      (hcont_f ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)) hXb_ge1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    rw [ofReal_div_cpow_em2 h2X_pos hb_pos (1 - s),
      ofReal_div_cpow_em2 hX_pos hb_pos (1 - s),
      ofReal_mul_cpow_em2 zero_lt_two hX_pos (1 - s)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have hb_cancel : (b : ℂ) ^ (1 - s) = (b : ℂ) ^ (-s) * (b : ℂ) := by
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hbc_ne, Complex.cpow_one]
    have hb_ns_ne : (b : ℂ) ^ (-s) ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos] at hn
      exact (Real.rpow_pos_of_pos hb_pos _).ne' hn
    rw [hb_cancel, CriticalBorn.dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [hbc_ne, hb_ns_ne, h1s_ne]
  have h2Xb_ge1 : (1 : ℝ) ≤ (2 * X : ℝ) / (b : ℝ) := hXb_ge1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_f ((X : ℝ) / (b : ℝ)) (M₁ : ℝ) hXb_ge1 hM1_lo)
    (hcont_f (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_f ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)) hXb_ge1 hle_2)
    (hcont_f ((2 * X : ℝ) / (b : ℝ)) (M₂ : ℝ) h2Xb_ge1
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hM2_lo))
  have hint_diff : (∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
      (∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) =
      (∫ u in ((2 * X : ℝ) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
        (∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s)) := by
    dsimp only [f] at hsplit_a hsplit_b
    linear_combination hsplit_a - hsplit_b
  have he1 := hend_bound X le_rfl
  have he2 := hend_bound (2 * X) (by omega)
  dsimp only at he1 he2
  rw [Nat.cast_mul, Nat.cast_ofNat] at he2
  have htot_inner :
      ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
          ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)‖ ≤
        3 * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) +
          (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(1 + 2 * σ)) := by
    have htri1 := norm_add_le
      ((∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s))
      ((∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
        ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s))
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_sub_le
      (∫ u in ((2 * X : ℝ) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s))
      (∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s))
    rw [← hint_diff] at htri2
    dsimp only [f] at hstep_em2
    linarith
  have hlhs_eq : (b : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
      CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) =
      (b : ℂ) ^ (-s) * ((∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
        ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) := by
    rw [mul_sub, hint_exact]
  have hb_norm : ‖(b : ℂ) ^ (-s)‖ = (b : ℝ) ^ (-(2 * σ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos,
      Complex.neg_re, hs_re]
  have hprod0 : (b : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) =
      (X : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.mul_rpow hb_pos.le hXb_pos.le, mul_div_cancel₀ _ hb_pos.ne']
  have hprod1 : (b : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(1 + 2 * σ)) =
      (b : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)) := by
    rw [Real.div_rpow hX_pos.le hb_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hb_pos.le (-(1 + 2 * σ))]
    have hb_c : (b : ℝ) ^ (-(2 * σ)) * (b : ℝ) ^ (-(-(1 + 2 * σ))) = (b : ℝ) := by
      rw [← Real.rpow_add hb_pos, show -(2 * σ) + -(-(1 + 2 * σ)) = 1 by ring, Real.rpow_one]
    calc (b : ℝ) ^ (-(2 * σ)) * ((X : ℝ) ^ (-(1 + 2 * σ)) * (b : ℝ) ^ (-(-(1 + 2 * σ))))
        = ((b : ℝ) ^ (-(2 * σ)) * (b : ℝ) ^ (-(-(1 + 2 * σ)))) * (X : ℝ) ^ (-(1 + 2 * σ)) := by
          ring
      _ = (b : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)) := by rw [hb_c]
  rw [hlhs_eq, norm_mul, hb_norm]
  calc (b : ℝ) ^ (-(2 * σ)) *
        ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
          ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)‖
      ≤ (b : ℝ) ^ (-(2 * σ)) *
          (3 * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) +
            (1 + ω ^ 2) * ((X : ℝ) / (b : ℝ)) ^ (-(1 + 2 * σ))) :=
        mul_le_mul_of_nonneg_left htot_inner (Real.rpow_nonneg hb_pos.le _)
    _ = 3 * ((b : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ))) +
          (1 + ω ^ 2) * ((b : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(1 + 2 * σ))) := by ring
    _ = 3 * (X : ℝ) ^ (-(2 * σ)) + (1 + ω ^ 2) * (b : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)) := by
        rw [hprod0, hprod1]; ring

/-- Second-order Euler–Maclaurin approximation on a logarithmic divisor fiber `(log m) m^{-s}`
(`1 ≤ d ≤ X`). -/
private lemma fiber_log_cpow_sum_approx_em2 {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / d + 1
    let M₂ := (2 * X - 1) / d + 1
    let c_mode : ℂ := -1 / (1 - s) +
      (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
    ‖(d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
            ((1 / (d : ℝ) : ℝ) : ℂ)))‖ ≤
      Real.log (4 * (X : ℝ)) *
        (3 * (X : ℝ) ^ (-(2 * σ)) + 3 * (1 + ω ^ 2) * (d : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ))) := by
  intro s M₁ M₂ c_mode
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_lt1 : s.re < 1 := by linarith only [hs_re, hσ1]
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have h2s_ne : (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := two_cpow_one_sub_sub_one_ne_zero_em2 hs_lt1
  have hX1 : 1 ≤ X := le_trans hd1 hdX
  have hd2X : d ≤ 2 * X := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9; linarith only [this, hX_ge1]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le
    rwa [Real.log_exp] at h
  obtain ⟨hM1_ge1, hM1_lo, _⟩ := fibreStart_bounds_em2 hd1 hdX
  obtain ⟨_, hM2_lo, hM2_hi⟩ := fibreStart_bounds_em2 hd1 hd2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_ge1
  have hM2_le_4X : (M₂ : ℝ) ≤ 4 * (X : ℝ) := by
    have h2Xd : ((2 * X : ℕ) : ℝ) / (d : ℝ) ≤ 2 * (X : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact div_le_self (by positivity) (Nat.one_le_cast.mpr hd1)
    linarith only [hM2_hi, h2Xd, hX_ge1]
  have hXd_ge1 : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdX)
  have hXd_pos : (0 : ℝ) < (X : ℝ) / (d : ℝ) := lt_of_lt_of_le zero_lt_one hXd_ge1
  let fn : ℝ → ℂ := fun u => (Real.log u : ℂ) * (u : ℂ) ^ (-s)
  let fn' : ℝ → ℂ := fun u => (u : ℂ) ^ (-s - 1) * (1 - s * (Real.log u : ℂ))
  let fn'' : ℝ → ℂ := fun u =>
    (u : ℂ) ^ (-s - 2) * (-(2 * s + 1) + s * (s + 1) * (Real.log u : ℂ))
  have hfn_d : ∀ u ∈ Set.Ici (M₁ : ℝ), HasDerivAt fn (fn' u) u := fun u hu => by
    have hu0 : 0 < u := lt_of_lt_of_le hM1_pos hu
    have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hd1_u : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log hu0.ne').ofReal_comp
    have hd2_u := hasDerivAt_ofReal_cpow_const_pos_em2 (c := -s) hu0
    refine (hd1_u.mul hd2_u).congr_deriv ?_
    have hcp : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 1) * (u : ℂ) := by
      conv_lhs => rw [show (-s : ℂ) = (-s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ huc_ne, Complex.cpow_one]
    dsimp only [fn']
    rw [hcp, Complex.ofReal_inv]
    field_simp [huc_ne]; try ring
  have hfn'_d : ∀ u ∈ Set.Ici (M₁ : ℝ), HasDerivAt fn' (fn'' u) u := fun u hu => by
    have hu0 : 0 < u := lt_of_lt_of_le hM1_pos hu
    have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hd1_u := hasDerivAt_ofReal_cpow_const_pos_em2 (c := -s - 1) hu0
    have hd2_u : HasDerivAt (fun y : ℝ => (1 : ℂ) - s * (Real.log y : ℂ))
        (0 - s * ((u⁻¹ : ℝ) : ℂ)) u :=
      (hasDerivAt_const u (1 : ℂ)).sub (((Real.hasDerivAt_log hu0.ne').ofReal_comp).const_mul s)
    refine (hd1_u.mul hd2_u).congr_deriv ?_
    have hcp : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      conv_lhs => rw [show (-s - 1 : ℂ) = (-s - 2) + 1 by ring]
      rw [Complex.cpow_add _ _ huc_ne, Complex.cpow_one]
    dsimp only [fn'']
    rw [show -s - 1 - 1 = -s - 2 by ring, hcp, Complex.ofReal_inv]
    field_simp [huc_ne]; try ring
  have hfn''_c : ContinuousOn fn'' (Set.Ici (M₁ : ℝ)) :=
    (continuousOn_ofReal_cpow_Ici_pos_em2 (-s - 2) hM1_pos).mul
      (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_ofReal_log_Ici_pos_em2 hM1_pos)))
  have hcont_fn : ∀ A B : ℝ, 1 ≤ A → A ≤ B → IntervalIntegrable fn volume A B := fun A B hA hAB =>
    (((continuousOn_ofReal_log_Ici_pos_em2 (lt_of_lt_of_le zero_lt_one hA)).mul
      (continuousOn_ofReal_cpow_Ici_pos_em2 (-s) (lt_of_lt_of_le zero_lt_one hA))).mono
        Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hAB
  -- 1. Second-order Euler–Maclaurin bound on `[M₁, M₂)`:
  have hstep_em2 :
      ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u‖ ≤
        Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) +
          3 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(1 + 2 * σ)) := by
    rw [sum_Ico_sub_integral_eq_em2 hM12 hfn_d hfn'_d hfn''_c]
    have hM2_ge : (X : ℝ) / (d : ℝ) ≤ (M₂ : ℝ) := hM1_lo.trans (by exact_mod_cast hM12)
    have hfn_end : ∀ {M : ℕ}, M₁ ≤ M → M ≤ M₂ →
        ‖fn (M : ℝ)‖ ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by
      intro M hlo hhi
      have hMr_lo : (X : ℝ) / (d : ℝ) ≤ (M : ℝ) := hM1_lo.trans (by exact_mod_cast hlo)
      have hMr_pos : 0 < (M : ℝ) := lt_of_lt_of_le hXd_pos hMr_lo
      have hMr_ge1 : (1 : ℝ) ≤ (M : ℝ) := hXd_ge1.trans hMr_lo
      have hMr_hi : (M : ℝ) ≤ 4 * (X : ℝ) := (by exact_mod_cast hhi : (M : ℝ) ≤ (M₂ : ℝ)).trans hM2_le_4X
      dsimp only [fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hMr_ge1),
        Complex.norm_cpow_eq_rpow_re_of_pos hMr_pos, Complex.neg_re, hs_re]
      exact mul_le_mul (Real.log_le_log hMr_pos hMr_hi)
        (Real.rpow_le_rpow_of_nonpos hXd_pos hMr_lo (by linarith))
        (Real.rpow_nonneg hMr_pos.le _) (by positivity)
    have hbdry : ‖(fn (M₁ : ℝ) - fn (M₂ : ℝ)) / 2‖ ≤
        Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by
      rw [norm_div, Complex.norm_ofNat]
      have ht := norm_sub_le (fn (M₁ : ℝ)) (fn (M₂ : ℝ))
      have hb1 := hfn_end le_rfl hM12
      have hb2 := hfn_end hM12 le_rfl
      linarith
    have hs_norm : ‖s‖ ≤ 1 + |ω| := by
      have ht := norm_add_le ((2 * σ : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
      dsimp only [s]; linarith
    have hs1_norm : ‖s + 1‖ ≤ 2 * (1 + |ω|) := by
      have hrew : s + 1 = ((2 * σ + 1 : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by
        dsimp only [s]; push_cast; ring
      rw [hrew]
      have ht := norm_add_le ((2 * σ + 1 : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
      linarith [abs_nonneg ω]
    have h2s1_norm : ‖-(2 * s + 1)‖ ≤ 3 * (1 + |ω|) ^ 2 := by
      rw [norm_neg]
      have ht1 := norm_add_le (2 * s) 1
      rw [norm_mul, Complex.norm_ofNat, norm_one] at ht1
      have ht : ‖2 * s + 1‖ ≤ 2 * (1 + |ω|) + 1 := by linarith [ht1, hs_norm]
      have hge1 : 1 ≤ 1 + |ω| := by linarith [abs_nonneg ω]
      nlinarith
    have hsq_ω : (1 + |ω|) ^ 2 ≤ 2 * (1 + ω ^ 2) := by
      have h1 : |ω| ^ 2 = ω ^ 2 := sq_abs ω
      have h2 : 0 ≤ (1 - |ω|) ^ 2 := sq_nonneg _
      linarith
    set N : ℕ := M₂ - M₁
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN_le : (N : ℝ) ≤ 2 * ((X : ℝ) / (d : ℝ)) := by
      have hsub : (N : ℝ) = (M₂ : ℝ) - (M₁ : ℝ) := Nat.cast_sub hM12
      have h2Xd : ((2 * X : ℕ) : ℝ) / (d : ℝ) = 2 * ((X : ℝ) / (d : ℝ)) := by
        push_cast; ring
      linarith [hM2_hi, hM1_lo, hXd_ge1, h2Xd]
    have hpt_rem : ∀ y ∈ Set.uIoc (0 : ℝ) (N : ℝ),
        ‖((GaloisForLFunctions.HTGeometry.bernoulliHalfPer y : ℝ) : ℂ) *
            fn'' (y + (M₁ : ℝ))‖ ≤
          (3 / 2 : ℝ) * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) := by
      intro y hy
      rw [Set.uIoc_of_le hN0] at hy
      have hu_ge : (X : ℝ) / (d : ℝ) ≤ y + (M₁ : ℝ) := by linarith [hy.1]
      have hu_pos : 0 < y + (M₁ : ℝ) := lt_of_lt_of_le hXd_pos hu_ge
      have hu_ge1 : 1 ≤ y + (M₁ : ℝ) := hXd_ge1.trans hu_ge
      have hu_hi : y + (M₁ : ℝ) ≤ 4 * (X : ℝ) := by
        have hN_sub : (N : ℝ) + (M₁ : ℝ) = (M₂ : ℝ) := by rw [Nat.cast_sub hM12]; ring
        linarith [hy.2, hN_sub, hM2_le_4X]
      have hlog_nn : 0 ≤ Real.log (y + (M₁ : ℝ)) := Real.log_nonneg hu_ge1
      have hlog_le : Real.log (y + (M₁ : ℝ)) ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_le_log hu_pos hu_hi
      have hcoeff_bd :
          ‖-(2 * s + 1) + s * (s + 1) * (Real.log (y + (M₁ : ℝ)) : ℂ)‖ ≤
            10 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) := by
        have htri := norm_add_le (-(2 * s + 1)) (s * (s + 1) * (Real.log (y + (M₁ : ℝ)) : ℂ))
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn] at htri
        have hss1 : ‖s‖ * ‖s + 1‖ ≤ 2 * (1 + |ω|) ^ 2 := by
          have hm := mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)
          linarith
        have hterm2 : ‖s‖ * ‖s + 1‖ * Real.log (y + (M₁ : ℝ)) ≤
            2 * (1 + |ω|) ^ 2 * Real.log (4 * (X : ℝ)) :=
          mul_le_mul hss1 hlog_le hlog_nn (by positivity)
        have hterm1 : ‖-(2 * s + 1)‖ ≤ 3 * (1 + |ω|) ^ 2 * Real.log (4 * (X : ℝ)) := by
          calc ‖-(2 * s + 1)‖ ≤ (3 * (1 + |ω|) ^ 2) * 1 := by rw [mul_one]; exact h2s1_norm
            _ ≤ 3 * (1 + |ω|) ^ 2 * Real.log (4 * (X : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog4X_ge1 (by positivity)
        have h5 : 5 * (1 + |ω|) ^ 2 * Real.log (4 * (X : ℝ)) ≤
            10 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hsq_ω (by positivity : 0 ≤ 5 * Real.log (4 * (X : ℝ)))
          linarith
        linarith
      dsimp only [fn'']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
        show (-s - 2).re = -(2 * σ) - 2 by simp [s]]
      have hbern := GaloisForLFunctions.HTGeometry.abs_bernoulliHalfPer_le y
      have hrpow_le : (y + (M₁ : ℝ)) ^ (-(2 * σ) - 2) ≤ ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) :=
        Real.rpow_le_rpow_of_nonpos hXd_pos hu_ge (by linarith)
      calc |GaloisForLFunctions.HTGeometry.bernoulliHalfPer y| *
              ((y + (M₁ : ℝ)) ^ (-(2 * σ) - 2) *
                ‖-(2 * s + 1) + s * (s + 1) * (Real.log (y + (M₁ : ℝ)) : ℂ)‖)
          ≤ (1 / 8 : ℝ) *
              (((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) *
                (10 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)))) :=
            mul_le_mul hbern (mul_le_mul hrpow_le hcoeff_bd (norm_nonneg _) (by positivity))
              (by positivity) (by norm_num)
        _ ≤ (3 / 2 : ℝ) * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
              ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) := by
            have : 0 ≤ (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
                ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) := by positivity
            linarith
    have hint_rem := intervalIntegral.norm_integral_le_of_norm_le_const hpt_rem
    rw [sub_zero, abs_of_nonneg hN0] at hint_rem
    have hrem_bd :
        ‖∫ y in (0 : ℝ)..(N : ℝ),
            ((GaloisForLFunctions.HTGeometry.bernoulliHalfPer y : ℝ) : ℂ) *
              fn'' (y + (M₁ : ℝ))‖ ≤
          3 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(1 + 2 * σ)) := by
      refine hint_rem.trans ?_
      calc (3 / 2 : ℝ) * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
              ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) * (N : ℝ)
          ≤ (3 / 2 : ℝ) * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
              ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) * (2 * ((X : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hN_le (by positivity)
        _ = 3 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
              (((X : ℝ) / (d : ℝ)) ^ (-(2 * σ) - 2) * (((X : ℝ) / (d : ℝ)) ^ (1 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = 3 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
              ((X : ℝ) / (d : ℝ)) ^ (-(1 + 2 * σ)) := by
            rw [← Real.rpow_add hXd_pos]; congr 2; ring
    exact (norm_sub_le _ _).trans (add_le_add hbdry hrem_bd)
  -- 2. Endpoint integral discrepancies on `[X / d, M₁]` and `[2 X / d, M₂]`:
  have hend_bound : ∀ (Y : ℕ), X ≤ Y → Y ≤ 2 * X →
      let M := (Y - 1) / d + 1
      ‖∫ u in ((Y : ℝ) / (d : ℝ))..(M : ℝ), fn u‖ ≤
        Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by
    intro Y hXY _ M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds_em2 hd1 (le_trans hdX hXY)
    have hYd_ge : (X : ℝ) / (d : ℝ) ≤ (Y : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hXY) hd_pos.le
    have hM_le_M2 : M ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    have hM_le_4X : (M : ℝ) ≤ 4 * (X : ℝ) :=
      (by exact_mod_cast hM_le_M2 : (M : ℝ) ≤ (M₂ : ℝ)).trans hM2_le_4X
    have hf_u : ∀ u ∈ Set.uIoc ((Y : ℝ) / (d : ℝ)) (M : ℝ),
        ‖fn u‖ ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := fun u hu => by
      rw [Set.uIoc_of_le hM_lo] at hu
      have hu_ge : (X : ℝ) / (d : ℝ) ≤ u := hYd_ge.trans hu.1.le
      have hu0 : 0 < u := lt_of_lt_of_le hXd_pos hu_ge
      have hu_ge1 : 1 ≤ u := hXd_ge1.trans hu_ge
      dsimp only [fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu_ge1),
        Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
      exact mul_le_mul (Real.log_le_log hu0 (hu.2.trans hM_le_4X))
        (Real.rpow_le_rpow_of_nonpos hXd_pos hu_ge (by linarith))
        (Real.rpow_nonneg hu0.le _) (by positivity)
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const hf_u
    rw [abs_of_nonneg (sub_nonneg.mpr hM_lo)] at hm
    calc ‖∫ u in ((Y : ℝ) / (d : ℝ))..(M : ℝ), fn u‖
        ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) *
            ((M : ℝ) - (Y : ℝ) / (d : ℝ)) := hm
      _ ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := mul_one _
  have hle_2 : (X : ℝ) / (d : ℝ) ≤ (2 * X : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hd_pos.le
  have hint_exact : (d : ℂ) ^ (-s) * (∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) =
      CriticalBorn.dyadicSmoothMode s X *
        ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
          ((1 / (d : ℝ) : ℝ) : ℂ))) := by
    let H_prim : ℝ → ℂ := fun y =>
      (y : ℂ) ^ (1 - s) * (Real.log y : ℂ) / (1 - s) - (y : ℂ) ^ (1 - s) / (1 - s) ^ 2
    have hd_prim : ∀ u ∈ Set.uIcc ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)),
        HasDerivAt H_prim (fn u) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hXd_pos hu.1
      have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      have hd_pow := hasDerivAt_ofReal_cpow_const_pos_em2 (c := 1 - s) hu0
      have hd_log : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
        (Real.hasDerivAt_log hu0.ne').ofReal_comp
      refine (((hd_pow.mul hd_log).div_const (1 - s)).sub
        (hd_pow.div_const ((1 - s) ^ 2))).congr_deriv ?_
      have hcp : (u : ℂ) ^ (1 - s) = (u : ℂ) ^ (-s) * (u : ℂ) := by
        rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ huc_ne, Complex.cpow_one]
      dsimp only [fn]
      rw [show (1 : ℂ) - s - 1 = -s by ring, hcp, Complex.ofReal_inv]
      field_simp [h1s_ne, huc_ne]; try ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
      (hcont_fn ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)) hXd_ge1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have hlog_q1 : Real.log ((X : ℝ) / (d : ℝ)) = Real.log (X : ℝ) - Real.log (d : ℝ) :=
      Real.log_div hX_pos.ne' hd_pos.ne'
    have hlog_q2 : Real.log ((2 * X : ℝ) / (d : ℝ)) =
        Real.log 2 + Real.log (X : ℝ) - Real.log (d : ℝ) := by
      rw [Real.log_div h2X_pos.ne' hd_pos.ne', Real.log_mul two_ne_zero hX_pos.ne']
    have hdc_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have hd_cancel : (d : ℂ) ^ (1 - s) = (d : ℂ) ^ (-s) * (d : ℂ) := by
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hdc_ne, Complex.cpow_one]
    have hd_ns_ne : (d : ℂ) ^ (-s) ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos] at hn
      exact (Real.rpow_pos_of_pos hd_pos _).ne' hn
    dsimp only [H_prim, c_mode]
    rw [hlog_q1, hlog_q2,
      ofReal_div_cpow_em2 hX_pos hd_pos (1 - s),
      ofReal_div_cpow_em2 h2X_pos hd_pos (1 - s),
      ofReal_mul_cpow_em2 zero_lt_two hX_pos (1 - s)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    rw [hd_cancel, CriticalBorn.dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    push_cast
    field_simp [hdc_ne, hd_ns_ne, h1s_ne, h2s_ne]; try ring
  have h2Xd_ge1 : (1 : ℝ) ≤ (2 * X : ℝ) / (d : ℝ) := hXd_ge1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_fn ((X : ℝ) / (d : ℝ)) (M₁ : ℝ) hXd_ge1 hM1_lo)
    (hcont_fn (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_fn ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)) hXd_ge1 hle_2)
    (hcont_fn ((2 * X : ℝ) / (d : ℝ)) (M₂ : ℝ) h2Xd_ge1
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hM2_lo))
  have hint_diff : (∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
      (∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) =
      (∫ u in ((2 * X : ℝ) / (d : ℝ))..(M₂ : ℝ), fn u) -
        (∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u) := by
    linear_combination hsplit_a - hsplit_b
  have he1 := hend_bound X le_rfl (by omega)
  have he2 := hend_bound (2 * X) (by omega) le_rfl
  dsimp only at he1 he2
  rw [Nat.cast_mul, Nat.cast_ofNat] at he2
  have htot_inner :
      ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
          ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u‖ ≤
        3 * Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) +
          3 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(1 + 2 * σ)) := by
    have htri1 := norm_add_le
      ((∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u)
      ((∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
        ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u)
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_sub_le
      (∫ u in ((2 * X : ℝ) / (d : ℝ))..(M₂ : ℝ), fn u)
      (∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u)
    rw [← hint_diff] at htri2
    linarith
  have hlhs_eq : (d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
      CriticalBorn.dyadicSmoothMode s X *
        ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
          ((1 / (d : ℝ) : ℝ) : ℂ))) =
      (d : ℂ) ^ (-s) * ((∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
        ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) := by
    rw [mul_sub, hint_exact]
  have hd_norm : ‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-(2 * σ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
      Complex.neg_re, hs_re]
  have hprod0 : (d : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) =
      (X : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.mul_rpow hd_pos.le hXd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  have hprod1 : (d : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(1 + 2 * σ)) =
      (d : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)) := by
    rw [Real.div_rpow hX_pos.le hd_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hd_pos.le (-(1 + 2 * σ))]
    have hd_c : (d : ℝ) ^ (-(2 * σ)) * (d : ℝ) ^ (-(-(1 + 2 * σ))) = (d : ℝ) := by
      rw [← Real.rpow_add hd_pos, show -(2 * σ) + -(-(1 + 2 * σ)) = 1 by ring, Real.rpow_one]
    calc (d : ℝ) ^ (-(2 * σ)) * ((X : ℝ) ^ (-(1 + 2 * σ)) * (d : ℝ) ^ (-(-(1 + 2 * σ))))
        = ((d : ℝ) ^ (-(2 * σ)) * (d : ℝ) ^ (-(-(1 + 2 * σ)))) * (X : ℝ) ^ (-(1 + 2 * σ)) := by
          ring
      _ = (d : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)) := by rw [hd_c]
  change ‖(d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - _‖ ≤ _
  rw [hlhs_eq, norm_mul, hd_norm]
  calc (d : ℝ) ^ (-(2 * σ)) *
        ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
          ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u‖
      ≤ (d : ℝ) ^ (-(2 * σ)) *
          (3 * Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) +
            3 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(1 + 2 * σ))) :=
        mul_le_mul_of_nonneg_left htot_inner (Real.rpow_nonneg hd_pos.le _)
    _ = 3 * Real.log (4 * (X : ℝ)) *
          ((d : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ))) +
          3 * (1 + ω ^ 2) * Real.log (4 * (X : ℝ)) *
            ((d : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(1 + 2 * σ))) := by ring
    _ = Real.log (4 * (X : ℝ)) *
          (3 * (X : ℝ) ^ (-(2 * σ)) + 3 * (1 + ω ^ 2) * (d : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ))) := by
        rw [hprod0, hprod1]; ring

/-- **Second-order trapezoidal Euler–Maclaurin Type-I decoupling across all `ω ∈ ℝ`
(`0 < σ < 1 / 2`, `U, V ≥ 1`, `32 U V ≤ X`):**
eliminates linear `|ω|` growth up to `|ω| ≤ √(X / (U V))`, keeping the Type-I error flat at
`O(log(4 X) U V X^{-2σ})` across the parabolic core and quadratic `(1 + ω²) (U V)² X^{-1 - 2σ}`
beyond it. -/
theorem norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_em2
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_EM2 : ℝ, 0 < C_EM2 ∧
      ∀ (ω : ℝ) {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 32 * U * V ≤ X →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_EM2 * Real.log (4 * (X : ℝ)) *
            (((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) +
              (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ))) := by
  obtain ⟨C_BV, hC_BV1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  set C_EM2 : ℝ := 4096 * C_BV
  refine ⟨C_EM2, by dsimp only [C_EM2]; positivity, ?_⟩
  intro ω U V X hU1 hV1 h32UVX s
  have hX1 : 1 ≤ X := by nlinarith
  have h2X1 : 1 ≤ 2 * X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9; linarith only [this, hX_ge1]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le
    rwa [Real.log_exp] at h
  have hsupp_jc : ∀ d : ℕ, 32 * V < d → jetClearedMoebius V d = 0 := by
    intro d hd_gt
    change (if d = 0 then _ else _) = 0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨hjet0, hjet1⟩ := jetClearedMoebius_doubleJet_annihilation hV1
  -- Term 1: `-(∑_{X ≤ n < 2 X} (ζ * Λ_{≤ U} * μ̂_V)(n) n^{-s})`.
  let G : ArithmeticFunction ℝ :=
    _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * jetClearedMoebius V
  have hG_supp : ∀ b : ℕ, 32 * U * V < b → G b = 0 := by
    intro b hb
    dsimp only [G]
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hprod : p.1 * p.2 = b := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [_root_.RHTower.Sieve.truncAF_apply]
    by_cases hp1 : p.1 ≤ U
    · by_cases hp2 : p.2 ≤ 32 * V
      · exfalso
        have : p.1 * p.2 ≤ 32 * U * V := by
          calc p.1 * p.2 ≤ U * (32 * V) := Nat.mul_le_mul hp1 hp2
            _ = 32 * U * V := by ring
        omega
      · rw [if_pos hp1, hsupp_jc p.2 (by omega), mul_zero]
    · simp [hp1]
  have hG_prod : ∀ φ : ℕ → ℝ,
      (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * φ b) =
        ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt r : ℝ) * jetClearedMoebius V d * φ (r * d) := by
    intro φ
    have hbij : (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * φ b) =
        ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt p.1 : ℝ) * jetClearedMoebius V p.2 * φ (p.1 * p.2) := by
      dsimp only [G]
      simp_rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      rw [Finset.sum_sigma']
      let S_sig := ((Finset.Icc 1 (32 * U * V)).sigma fun b => b.divisorsAntidiagonal).filter
        fun x => x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V
      let f_sig : (Σ _b : ℕ, ℕ × ℕ) → ℝ := fun x =>
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1 *
          jetClearedMoebius V x.2.2 * φ x.1
      have hfilt :
          (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) =
            ∑ x ∈ S_sig, f_sig x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
        rw [Finset.mem_filter] at hnot
        have h_or : ¬(x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V) := fun hc => hnot ⟨hx, hc⟩
        dsimp only [f_sig]
        rw [_root_.RHTower.Sieve.truncAF_apply]
        by_cases h1 : x.2.1 ≤ U
        · have h2 : 32 * V < x.2.2 := by omega
          rw [if_pos h1, hsupp_jc x.2.2 h2, mul_zero, zero_mul]
        · simp [h1]
      change (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
      rw [hfilt]
      symm
      refine Finset.sum_bij'
        (fun p _ => ⟨p.1 * p.2, p⟩)
        (fun x _ => x.2)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hr, hd⟩
          rw [Finset.mem_Icc] at hr hd
          have hhi : p.1 * p.2 ≤ 32 * U * V := by
            calc p.1 * p.2 ≤ U * (32 * V) := Nat.mul_le_mul hr.2 hd.2
              _ = 32 * U * V := by ring
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.1 hd.1, hhi⟩,
              Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hr.1 hd.1).ne'⟩⟩, hr.2, hd.2⟩)
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hsig, h1U, h2V⟩
          rcases Finset.mem_sigma.mp hsig with ⟨hx_icc, hanti⟩
          have hx_lo : 1 ≤ x.1 := (Finset.mem_Icc.mp hx_icc).1
          have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
          have hx1_pos : 1 ≤ x.2.1 := by
            rcases eq_or_ne x.2.1 0 with h0 | _
            · exfalso; rw [h0, zero_mul] at hprod; omega
            · omega
          have hx2_pos : 1 ≤ x.2.2 := by
            rcases eq_or_ne x.2.2 0 with h0 | _
            · exfalso; rw [h0, mul_zero] at hprod; omega
            · omega
          exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hx1_pos, h1U⟩, Finset.mem_Icc.mpr ⟨hx2_pos, h2V⟩⟩)
        (fun _ _ => rfl)
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hsig, _⟩
          rcases Finset.mem_sigma.mp hsig with ⟨_, hanti⟩
          have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
          cases x with | mk b pair => dsimp only at hprod ⊢; subst hprod; rfl)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hr, _⟩
          rw [Finset.mem_Icc] at hr
          dsimp only [f_sig]
          rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hr.2])
    rw [hbij, Finset.sum_product]
  have hG_div_zero : (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * (1 / (b : ℝ))) = 0 := by
    rw [hG_prod (fun b => 1 / (b : ℝ))]
    have hinner : ∀ r ∈ Finset.Icc 1 U,
        (∑ d ∈ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt r : ℝ) * jetClearedMoebius V d * (1 / ((r * d : ℕ) : ℝ))) =
        ((ArithmeticFunction.vonMangoldt r : ℝ) / (r : ℝ)) *
          (∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d / (d : ℝ)) := by
      intro r _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl hinner]
    simp [hjet0]
  -- Pointwise bound `|G b| ≤ C_BV * log(4 X)` via `Λ * ζ = log` (`vonMangoldt_mul_zeta`):
  have hG_pt_le : ∀ b ∈ Finset.Icc 1 (32 * U * V),
      |G b| ≤ C_BV * Real.log (4 * (X : ℝ)) := by
    intro b hb
    obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb
    have hb_le_X : b ≤ X := le_trans hb_hi h32UVX
    dsimp only [G]
    rw [ArithmeticFunction.mul_apply]
    calc |∑ p ∈ b.divisorsAntidiagonal,
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U p.1 *
              jetClearedMoebius V p.2|
        ≤ ∑ p ∈ b.divisorsAntidiagonal,
            |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U p.1 *
              jetClearedMoebius V p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ b.divisorsAntidiagonal,
            (ArithmeticFunction.vonMangoldt p.1 : ℝ) * C_BV := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, _root_.RHTower.Sieve.truncAF_apply]
          have h1 : |if p.1 ≤ U then (ArithmeticFunction.vonMangoldt p.1 : ℝ) else 0| ≤
              ArithmeticFunction.vonMangoldt p.1 := by
            split_ifs
            · exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
            · rw [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
          exact mul_le_mul h1 (hC_BV V hV1 p.2) (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
      _ = C_BV * ((ArithmeticFunction.vonMangoldt *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b) := by
          rw [← Finset.sum_mul, mul_comm C_BV, ArithmeticFunction.mul_apply]
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp2_ne : p.2 ≠ 0 := by
            intro h0
            have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
            rw [h0, mul_zero] at hprod; omega
          simp [ArithmeticFunction.zeta_apply, hp2_ne]
      _ = C_BV * Real.log (b : ℝ) := by
          rw [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
      _ ≤ C_BV * Real.log (4 * (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (Real.log_le_log (Nat.cast_pos.mpr hb1) ?_) (by positivity)
          have : (b : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hb_le_X
          linarith
  have hG_sum_one :
      (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) ≤
        32 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) := by
    calc (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|)
        ≤ ∑ _b ∈ Finset.Icc 1 (32 * U * V), (C_BV * Real.log (4 * (X : ℝ))) :=
          Finset.sum_le_sum hG_pt_le
      _ = 32 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
          ring
  have hG_sum_lin :
      (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| * (b : ℝ)) ≤
        1024 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) ^ 2 := by
    calc (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| * (b : ℝ))
        ≤ ∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| * (32 * ((U * V : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hb_hi : (b : ℝ) ≤ ((32 * U * V : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hb).2
          push_cast at hb_hi ⊢; linarith
      _ = (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) * (32 * ((U * V : ℕ) : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (32 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ)) * (32 * ((U * V : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hG_sum_one (by positivity)
      _ = 1024 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) ^ 2 := by ring
  have hterm1_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
        ((b : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) := by
    have hassoc : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * jetClearedMoebius V =
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G := mul_assoc _ _ _
    simp_rw [hassoc]
    have h1 : (∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico X (2 * X),
          (∑ p ∈ n.divisorsAntidiagonal,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1 : ℝ) : ℂ) * (G p.2 : ℂ)) *
            (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [h1, _root_.RHTower.Sieve.sum_conv_mul_Ico_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
      (fun a => (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) a : ℝ) : ℂ))
      (fun b => (G b : ℂ)) (fun n => (n : ℂ) ^ (-s))]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 32 * U * V ≤ 2 * X))]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hzeta : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) = 1 := by
        simp [ArithmeticFunction.zeta_apply]; omega
      have hmul_cpow : ((m * b : ℕ) : ℂ) ^ (-s) = (b : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
        have hm_c := Complex.mul_cpow_ofReal_nonneg hm_pos.le hb_pos.le (-s)
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hm_c
        rw [Nat.cast_mul, hm_c, mul_comm]
      rw [hzeta, Complex.ofReal_one, one_mul, hmul_cpow]
    · intro b hb hnot
      rw [Finset.mem_Icc] at hb hnot
      rw [hG_supp b (by omega), Complex.ofReal_zero, zero_mul]
  have hterm1_bd :
      ‖-(∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
              jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))‖ ≤
        Real.log (4 * (X : ℝ)) *
          (96 * C_BV * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) +
            1024 * C_BV * (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ))) := by
    rw [norm_neg, hterm1_conv]
    have hsub_zero :
        (∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
          ((b : ℂ) ^ (-s) *
            ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s))) =
        ∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
          (((b : ℂ) ^ (-s) *
              ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) -
            CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hzero :
          (∑ b ∈ Finset.Icc 1 (32 * U * V),
            (G b : ℂ) * (CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ))) = 0 := by
        have hrw : ∀ b ∈ Finset.Icc 1 (32 * U * V),
            (G b : ℂ) * (CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)) =
              CriticalBorn.dyadicSmoothMode s X * (((G b * (1 / (b : ℝ)) : ℝ) : ℂ)) := fun b _ => by
          push_cast; ring
        rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, ← Complex.ofReal_sum, hG_div_zero,
          Complex.ofReal_zero, mul_zero]
      rw [hzero, sub_zero]
    rw [hsub_zero]
    calc ‖∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
            (((b : ℂ) ^ (-s) *
                ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) -
              CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ))‖
        ≤ ∑ b ∈ Finset.Icc 1 (32 * U * V),
            |G b| * (3 * (X : ℝ) ^ (-(2 * σ)) +
              (1 + ω ^ 2) * (b : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
          obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (fiber_cpow_sum_approx_em2 hσ0 hσ1 ω hb1 (le_trans hb_hi h32UVX)) (abs_nonneg _)
      _ = 3 * (X : ℝ) ^ (-(2 * σ)) * (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) +
            (1 + ω ^ 2) * (X : ℝ) ^ (-(1 + 2 * σ)) *
              (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| * (b : ℝ)) := by
          have hc : ∀ b ∈ Finset.Icc 1 (32 * U * V),
              |G b| * (3 * (X : ℝ) ^ (-(2 * σ)) +
                (1 + ω ^ 2) * (b : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ))) =
              (3 * (X : ℝ) ^ (-(2 * σ))) * |G b| +
                ((1 + ω ^ 2) * (X : ℝ) ^ (-(1 + 2 * σ))) * (|G b| * (b : ℝ)) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * (X : ℝ) ^ (-(2 * σ)) *
              (32 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ)) +
            (1 + ω ^ 2) * (X : ℝ) ^ (-(1 + 2 * σ)) *
              (1024 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hG_sum_one (by positivity))
            (mul_le_mul_of_nonneg_left hG_sum_lin (by positivity))
      _ = Real.log (4 * (X : ℝ)) *
            (96 * C_BV * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) +
              1024 * C_BV * (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ))) := by
          ring
  -- Term 2: `(∑_{X ≤ n < 2 X} (log * μ̂_V)(n) n^{-s}) - dyadicSmoothMode s X`.
  have hterm2_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
        ((d : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
            (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) := by
    have h1 : (∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico X (2 * X),
          (∑ p ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.log p.1 : ℂ) * (jetClearedMoebius V p.2 : ℂ)) *
            (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [h1, _root_.RHTower.Sieve.sum_conv_mul_Ico_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
      (fun a => (ArithmeticFunction.log a : ℂ))
      (fun b => (jetClearedMoebius V b : ℂ))
      (fun n => (n : ℂ) ^ (-s))]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right
      (by nlinarith only [hU1, h32UVX] : 32 * V ≤ 2 * X))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hmul_cpow : ((m * d : ℕ) : ℂ) ^ (-s) = (d : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
        have hm_c := Complex.mul_cpow_ofReal_nonneg hm_pos.le hd_pos.le (-s)
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hm_c
        rw [Nat.cast_mul, hm_c, mul_comm]
      rw [ArithmeticFunction.log_apply, hmul_cpow]; ring
    · intro d hd hnot
      rw [Finset.mem_Icc] at hd hnot
      rw [hsupp_jc d (by omega), Complex.ofReal_zero, zero_mul]
  have hV_le_UV : (V : ℝ) ≤ ((U * V : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left V hU1
  have hV_sum_one :
      (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|) ≤
        32 * C_BV * ((U * V : ℕ) : ℝ) := by
    calc (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|)
        ≤ ∑ _d ∈ Finset.Icc 1 (32 * V), C_BV := Finset.sum_le_sum fun d _ => hC_BV V hV1 d
      _ = 32 * C_BV * (V : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]; ring
      _ ≤ 32 * C_BV * ((U * V : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hV_le_UV (by positivity)
  have hV_sum_lin :
      (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (d : ℝ)) ≤
        1024 * C_BV * ((U * V : ℕ) : ℝ) ^ 2 := by
    calc (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (d : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (32 * ((U * V : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hd_hi : (d : ℝ) ≤ ((32 * V : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2
          push_cast at hd_hi
          linarith only [hd_hi, hV_le_UV]
      _ = (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|) * (32 * ((U * V : ℕ) : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (32 * C_BV * ((U * V : ℕ) : ℝ)) * (32 * ((U * V : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hV_sum_one (by positivity)
      _ = 1024 * C_BV * ((U * V : ℕ) : ℝ) ^ 2 := by ring
  let c_mode : ℂ := -1 / (1 - s) +
    (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
  have hterm2_main :
      (∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
        (CriticalBorn.dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
            ((1 / (d : ℝ) : ℝ) : ℂ))))) =
      CriticalBorn.dyadicSmoothMode s X := by
    have hrw : ∀ d ∈ Finset.Icc 1 (32 * V),
        ((jetClearedMoebius V d : ℝ) : ℂ) *
          (CriticalBorn.dyadicSmoothMode s X *
            ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
              ((1 / (d : ℝ) : ℝ) : ℂ)))) =
        (CriticalBorn.dyadicSmoothMode s X * ((Real.log (X : ℝ) : ℂ) + c_mode)) *
          (((jetClearedMoebius V d / (d : ℝ) : ℝ) : ℂ)) -
        CriticalBorn.dyadicSmoothMode s X *
          (((jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ) : ℝ) : ℂ)) := fun d _ => by
      push_cast; ring
    rw [Finset.sum_congr rfl hrw, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Complex.ofReal_sum, ← Complex.ofReal_sum, hjet0,
      show (∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) = -1
        by linarith only [hjet1]]
    push_cast; ring
  have hterm2_bd :
      ‖(∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X‖ ≤
        Real.log (4 * (X : ℝ)) *
          (96 * C_BV * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) +
            3072 * C_BV * (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ))) := by
    rw [hterm2_conv, ← hterm2_main, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc ‖∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
            (((d : ℂ) ^ (-s) *
                ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
                  (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) -
              CriticalBorn.dyadicSmoothMode s X *
                ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
                  ((1 / (d : ℝ) : ℝ) : ℂ))))‖
        ≤ ∑ d ∈ Finset.Icc 1 (32 * V),
            |jetClearedMoebius V d| *
              (Real.log (4 * (X : ℝ)) *
                (3 * (X : ℝ) ^ (-(2 * σ)) +
                  3 * (1 + ω ^ 2) * (d : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (fiber_log_cpow_sum_approx_em2 hσ0 hσ1 ω hd1
              (by nlinarith only [hd_hi, hU1, h32UVX])) (abs_nonneg _)
      _ = (3 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) *
              (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|) +
            (3 * Real.log (4 * (X : ℝ)) * (1 + ω ^ 2) * (X : ℝ) ^ (-(1 + 2 * σ))) *
              (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (d : ℝ)) := by
          have hc : ∀ d ∈ Finset.Icc 1 (32 * V),
              |jetClearedMoebius V d| *
                (Real.log (4 * (X : ℝ)) *
                  (3 * (X : ℝ) ^ (-(2 * σ)) +
                    3 * (1 + ω ^ 2) * (d : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ)))) =
              (3 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) * |jetClearedMoebius V d| +
                (3 * Real.log (4 * (X : ℝ)) * (1 + ω ^ 2) * (X : ℝ) ^ (-(1 + 2 * σ))) *
                  (|jetClearedMoebius V d| * (d : ℝ)) := fun _ _ => by ring
          rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (3 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) *
              (32 * C_BV * ((U * V : ℕ) : ℝ)) +
            (3 * Real.log (4 * (X : ℝ)) * (1 + ω ^ 2) * (X : ℝ) ^ (-(1 + 2 * σ))) *
              (1024 * C_BV * ((U * V : ℕ) : ℝ) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hV_sum_one (by positivity))
            (mul_le_mul_of_nonneg_left hV_sum_lin (by positivity))
      _ = Real.log (4 * (X : ℝ)) *
            (96 * C_BV * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) +
              3072 * C_BV * (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ))) := by
          ring
  unfold jetClearedDyadicTypeIMode
  have hadd_sub :
      (-(∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
              jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
        ∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
      CriticalBorn.dyadicSmoothMode s X =
      -(∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
              jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
        ((∑ n ∈ Finset.Ico X (2 * X),
            (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
          CriticalBorn.dyadicSmoothMode s X) := by ring
  rw [hadd_sub]
  have htri := (norm_add_le _ _).trans (add_le_add hterm1_bd hterm2_bd)
  refine htri.trans ?_
  dsimp only [C_EM2]
  have hA : 0 ≤ C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
    positivity
  have hB : 0 ≤ C_BV * Real.log (4 * (X : ℝ)) * (1 + ω ^ 2) *
      ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ)) := by positivity
  linarith

/-! ### Part 2: Cubic Crossover `|ω|_* = (X / (U V))^{2/3}` Uniform Over-Height Bound & Fixed `X^{1/9}` Super-Square-Root Saving -/

/-- **Second-order hybrid over-height uniform Type-I bound (`0 < σ < 1 / 2`, `32 U V ≤ X`,
`|ω| ≤ (π / 24) · X / (U V)`):**
crossing second-order trapezoidal Euler–Maclaurin (`|ω| ≤ (X / (U V))^{2/3}`) with Kuzmin–Landau
(`(X / (U V))^{2/3} < |ω| ≤ (π / 24) · X / (U V)`) bounds the Type-I error uniformly across **all**
`|ω| ≤ (π / 24) · X / (U V)` (including `ω = 0`) by `C_{hyb,2} (log(4 X))³ X^{1/3 - 2σ} (U V)^{2/3}`. -/
theorem norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_em2
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_hyb2 : ℝ, 0 < C_hyb2 ∧
      ∀ (ω : ℝ) {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 32 * U * V ≤ X →
        |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C_EM2, hCEM_pos, hCEM⟩ := norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_em2 hσ0 hσ1
  obtain ⟨C_KL, hCKL_pos, hCKL⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_kuzminLandau hσ0 hσ1
  set C_hyb2 : ℝ := 3 * C_EM2 + 2 * C_KL
  refine ⟨C_hyb2, by dsimp only [C_hyb2]; positivity, ?_⟩
  intro ω U V X hU1 hV1 h32UVX hω_hi s
  have hX2 : 2 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hUV_pos : (0 : ℝ) < ((U * V : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hU1 hV1)
  have hUV_le_X : ((U * V : ℕ) : ℝ) ≤ (X : ℝ) :=
    Nat.cast_le.mpr (by nlinarith only [h32UVX])
  have hratio_ge1 : (1 : ℝ) ≤ (X : ℝ) / ((U * V : ℕ) : ℝ) := (one_le_div hUV_pos).mpr hUV_le_X
  have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log (4 * (X : ℝ))
  have hL_le_L3 : L ≤ L ^ 3 := by
    have hsq : 1 ≤ L ^ 2 := one_le_pow₀ hlog_ge1
    nlinarith only [hlog_ge1, hsq]
  set ω_star : ℝ := ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
  have hω_star_ge1 : 1 ≤ ω_star := Real.one_le_rpow hratio_ge1 (by norm_num)
  have hω_star_pos : 0 < ω_star := lt_of_lt_of_le zero_lt_one hω_star_ge1
  have hUV_sub_le :
      ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) ≤
        (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
    have h1 : (((U * V : ℕ) : ℝ)) ^ (1 / 3 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hUV_pos.le hUV_le_X (by norm_num)
    have hUV_split : ((U * V : ℕ) : ℝ) =
        (((U * V : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hUV_pos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    calc ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
        = ((((U * V : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (-(2 * σ))) *
            (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
          conv_lhs => rw [hUV_split]
          ring
      _ ≤ ((X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (-(2 * σ))) *
            (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _))
            (by positivity)
      _ = (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; ring_nf
  by_cases hlow : |ω| ≤ ω_star
  · have hω2 : 1 + ω ^ 2 ≤ 2 * ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (4 / 3 : ℝ) := by
      have hsq : ω ^ 2 ≤ ω_star ^ 2 := by
        rw [← sq_abs ω]
        exact pow_le_pow_left₀ (abs_nonneg ω) hlow 2
      have hws2 : ω_star ^ 2 = ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (4 / 3 : ℝ) := by
        dsimp only [ω_star]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; norm_num
      have h1_le : 1 ≤ ω_star ^ 2 := one_le_pow₀ hω_star_ge1
      linarith
    have hquad_le :
        (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ)) ≤
          2 * ((X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) := by
      calc (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ))
          ≤ (2 * ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (4 / 3 : ℝ)) *
              ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hω2 (by positivity))
              (Real.rpow_nonneg hX_pos.le _)
        _ = 2 * (((X : ℝ) ^ (4 / 3 : ℝ) * (X : ℝ) ^ (-(1 + 2 * σ))) *
              ((((U * V : ℕ) : ℝ)) ^ (2 : ℝ) / (((U * V : ℕ) : ℝ)) ^ (4 / 3 : ℝ))) := by
            rw [Real.div_rpow hX_pos.le hUV_pos.le, Real.rpow_two]; ring
        _ = 2 * ((X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hUV_pos]
            congr 1; congr 1 <;> congr 1 <;> ring
    have hb := hCEM ω hU1 hV1 h32UVX
    dsimp only at hb
    calc ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ C_EM2 * L *
            (((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) +
              (1 + ω ^ 2) * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(1 + 2 * σ))) := hb
      _ ≤ C_EM2 * L ^ 3 *
            (3 * ((X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hL_le_L3 hCEM_pos.le)
            (by linarith [hUV_sub_le, hquad_le])
            (by positivity) (by positivity)
      _ ≤ C_hyb2 * L ^ 3 * (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
          dsimp only [C_hyb2]
          have : 0 ≤ C_KL * L ^ 3 * (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
            positivity
          linarith
  · have hgt : ω_star < |ω| := not_le.mp hlow
    have hω_pos : 0 < |ω| := lt_trans hω_star_pos hgt
    have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
    have hkl := hCKL hω_ne hU1 hV1 h32UVX hω_hi
    dsimp only at hkl
    have hdiv_le :
        (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤
          (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
      calc (X : ℝ) ^ (1 - 2 * σ) / |ω|
          ≤ (X : ℝ) ^ (1 - 2 * σ) / ω_star :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) hω_star_pos hgt.le
        _ = ((X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (2 / 3 : ℝ)) *
              (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
            dsimp only [ω_star]
            rw [Real.div_rpow hX_pos.le hUV_pos.le, div_div_eq_mul_div, mul_div_right_comm]
        _ = (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_sub hX_pos]; congr 1; congr 1; ring
    calc ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ C_KL * L ^ 3 *
            ((X : ℝ) ^ (1 - 2 * σ) / |ω| + ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))) := hkl
      _ ≤ C_KL * L ^ 3 *
            (2 * ((X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith [hdiv_le, hUV_sub_le]) (by positivity)
      _ ≤ C_hyb2 * L ^ 3 * (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
          dsimp only [C_hyb2]
          have : 0 ≤ C_EM2 * L ^ 3 * (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
            positivity
          linarith

/-- **Widened unconditional (`ζ`-free) uniform over-height Type-I power saving across
`u + v < 1 - (3 / 2) α` (`0 < σ < 1 / 2`, `0 ≤ α`, `α < 2 / 3`):**
strictly widens `u + v < 1 - 2α` past the critical-line exponent `α = 1 / 2`. -/
theorem zetaFree_uniform_overHeight_typeI_tendsto_zero_em2
    {σ α u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (_hα0 : 0 ≤ α) (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - (3 / 2 : ℝ) * α)
    (ω : ℕ → ℝ)
    (hω : ∀ᶠ X : ℕ in atTop,
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      |ω X| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ))) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      let s := ((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I
      (X : ℝ) ^ (-(1 - 2 * σ - α)) *
        ‖jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X‖)
      atTop (𝓝 0) := by
  obtain ⟨C_hyb2, hChyb_pos, hChyb⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_em2 hσ0 hσ1
  set δ : ℝ := (2 / 3 : ℝ) * (1 - (3 / 2 : ℝ) * α - (u + v))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto (fun X : ℕ => C_hyb2 * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < δ / 3)).tendsto_div_nhds_zero.comp
      h4).pow 3).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 3 ≠ 0), mul_zero] at h1
    have h2 : Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 3)) 3,
        ← Real.rpow_mul (by positivity), show δ / 3 * (3 : ℕ) = δ by push_cast; ring,
        Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
    simpa only [mul_zero] using h2.const_mul C_hyb2
  have hlim_gap : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with X _
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop 2, hlim_gap.eventually_ge_atTop 32, hω]
      with X hX2 hX32 hωX
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
    have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
      dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
    have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
      dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
    have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
      rw [Nat.cast_mul, Real.rpow_add hX_pos]
      exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
    have h32UV : 32 * U_X * V_X ≤ X := by
      have hr : ((32 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast
        calc (32 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
            = (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
              mul_le_mul hX32 hUV_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
      exact Nat.cast_le.mp hr
    have hb := hChyb (ω X) (le_max_left 1 _) (le_max_left 1 _) h32UV hωX
    have hUV_23 : (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) := by
      calc (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
          ≤ ((X : ℝ) ^ (u + v)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hUV_rpow (by norm_num)
        _ = (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) := by
            rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
    have hexp_eq :
        (X : ℝ) ^ (-(1 - 2 * σ - α)) *
          ((X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v))) =
        1 / (X : ℝ) ^ δ := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ), ← Real.rpow_neg hX_pos.le]
      congr 1; dsimp only [δ]; ring
    calc (X : ℝ) ^ (-(1 - 2 * σ - α)) *
          ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I) X‖
        ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) *
            (C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hX_pos.le _)
      _ ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) *
            (C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hUV_23 (by positivity))
            (Real.rpow_nonneg hX_pos.le _)
      _ = C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (-(1 - 2 * σ - α)) *
              ((X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)))) := by ring
      _ = C_hyb2 * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ) := by
          rw [hexp_eq]; ring

/-- **Fixed universal-cutoff (`U_X = V_X = max 1 ⌊X^{1/9}⌋₊`) super-square-root (`α = 1 / 2`)
uniform over-height Type-I vanishing (`0 < σ < 1 / 2`):**
strictly beats the full `RiemannHypothesis` square-root threshold `X^{1/2 - 2σ}` across all
`|ω(X)| ≤ (π / 24) · X / (U_X V_X)` (`≍ X^{7/9}`) with fixed `α`-independent polynomial cutoffs. -/
theorem zetaFree_uniform_overHeight_typeI_superSqrt_fixedNinthCutoff
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ω : ℕ → ℝ)
    (hω : ∀ᶠ X : ℕ in atTop,
      let U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
      |ω X| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * U_X : ℕ) : ℝ))) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
      let s := ((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I
      (X : ℝ) ^ (-(1 / 2 - 2 * σ)) *
        ‖jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X‖)
      atTop (𝓝 0) := by
  have h := zetaFree_uniform_overHeight_typeI_tendsto_zero_em2
    (α := 1 / 2) (u := 1 / 9) (v := 1 / 9)
    hσ0 hσ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ω hω
  simpa only [show (1 : ℝ) - 2 * σ - 1 / 2 = 1 / 2 - 2 * σ by ring] using h

/-! ### Part 3: All-Height Interval Montgomery–Vaughan Type-I Energy Bound and Unrestricted Growing-Clock Vanishing -/

private lemma card_divisorsAntidiagonal_eq_card_divisors {n : ℕ} (hn0 : n ≠ 0) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij' (fun p _ => p.2) (fun d _ => (n / d, d)) ?_ ?_ ?_ ?_
  · intro p hp
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    exact Nat.mem_divisors.mpr ⟨⟨p.1, by rw [mul_comm, hprod]⟩, hn0⟩
  · intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hdvd, hn0⟩
  · intro p hp
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp2_ne : p.2 ≠ 0 := fun h0 => hn0 (by rw [← hprod, h0, mul_zero])
    cases p with
    | mk a b =>
      dsimp only at hprod hp2_ne ⊢
      congr 1
      exact (Nat.eq_div_of_mul_eq_left hp2_ne hprod).symm
  · intro _ _; rfl

private lemma log_sub_log_ge_inv_two_mul {X m n : ℕ}
    (hX1 : 1 ≤ X) (hm : X ≤ m) (hmn : m < n) (hn : n < 2 * X) :
    1 / (2 * (X : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hm1 : 1 ≤ m := le_trans hX1 hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set u : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have h1_sub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = -u + 1 := by
    dsimp only [u]; push_cast; field_simp [hm1_pos.ne']; try ring
  have hexp_neg := Real.add_one_le_exp (-u)
  rw [← h1_sub] at hexp_neg
  have hexp_u : Real.exp u ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hm_mul := mul_le_mul_of_nonneg_left hexp_neg (by positivity : 0 ≤ Real.exp u * ((m + 1 : ℕ) : ℝ))
    have hlhs : Real.exp u * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        Real.exp u * (m : ℝ) := by field_simp [hm1_pos.ne']
    have hrhs : Real.exp u * ((m + 1 : ℕ) : ℝ) * Real.exp (-u) = ((m + 1 : ℕ) : ℝ) := by
      have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp u * ((m + 1 : ℕ) : ℝ) * Real.exp (-u)
          = (Real.exp u * Real.exp (-u)) * ((m + 1 : ℕ) : ℝ) := by ring
        _ = ((m + 1 : ℕ) : ℝ) := by rw [this, one_mul]
    linarith
  have hmn_div : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (n : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hm_pos.le
  have hlog := Real.log_le_log (Real.exp_pos u) (hexp_u.trans hmn_div)
  rw [Real.log_exp, Real.log_div hn_pos.ne' hm_pos.ne'] at hlog
  have hu_ge : 1 / (2 * (X : ℝ)) ≤ u := by
    dsimp only [u]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : m + 1 ≤ 2 * X := by omega
    exact_mod_cast this
  exact hu_ge.trans hlog

/-- **All-height (`∀ T > 0`) Montgomery–Vaughan energy bound on `jetClearedDyadicTypeIMode`
(`0 < σ < 1 / 2`, `k₀ ≠ 0`, `V ≥ 1`, `X ≥ 2`):**
combining `vonMangoldt_mul_zeta`, `sum_card_divisors_sq_le`, and
`interval_integral_normSq_expSum_le` bounds `∫_{-T}^T ‖jetClearedDyadicTypeIMode‖² dt` without any
upper height restriction on `T`. -/
theorem integral_normSq_jetClearedDyadicTypeIMode_le_allHeight
    {σ : ℝ} (hσ0 : 0 < σ) :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ {k₀ : ℤ}, k₀ ≠ 0 → ∀ (U : ℕ) {V X : ℕ}, 1 ≤ V → 2 ≤ X →
        ∀ {T : ℝ}, 0 < T →
          (∫ t in (-T)..T,
            ‖jetClearedDyadicTypeIMode U V
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) ≤
            C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (T + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
  obtain ⟨C_BV, hC_BV1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  set C_MV : ℝ := 6656 * C_BV ^ 2
  refine ⟨C_MV, by dsimp only [C_MV]; positivity, ?_⟩
  intro k₀ hk₀ U V X hV1 hX2 T hT_pos
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hk0_ge1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk₀
  let G : ArithmeticFunction ℝ :=
    _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * jetClearedMoebius V
  let a_I : ℕ → ℝ := fun n =>
    -(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n) +
      ((ArithmeticFunction.log * jetClearedMoebius V) n)
  -- 1. Coefficient divisor bound `|a_I n| ≤ 2 * C_BV * log(4 X) * d(n)` on `[X, 2 X)`:
  have haI_le : ∀ n ∈ Finset.Ico X (2 * X),
      |a_I n| ≤ 2 * C_BV * Real.log (4 * (X : ℝ)) * (n.divisors.card : ℝ) := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
    have hn1 : 1 ≤ n := le_trans hX1 hn_lo
    have hn0 : n ≠ 0 := by omega
    have hG_div : ∀ b : ℕ, 1 ≤ b → b ≤ n → |G b| ≤ C_BV * Real.log (4 * (X : ℝ)) := by
      intro b hb1 hbn
      dsimp only [G]
      rw [ArithmeticFunction.mul_apply]
      calc |∑ p ∈ b.divisorsAntidiagonal,
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U p.1 *
                jetClearedMoebius V p.2|
          ≤ ∑ p ∈ b.divisorsAntidiagonal,
              |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U p.1 *
                jetClearedMoebius V p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ b.divisorsAntidiagonal,
              (ArithmeticFunction.vonMangoldt p.1 : ℝ) * C_BV := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, _root_.RHTower.Sieve.truncAF_apply]
            have h1 : |if p.1 ≤ U then (ArithmeticFunction.vonMangoldt p.1 : ℝ) else 0| ≤
                ArithmeticFunction.vonMangoldt p.1 := by
              split_ifs
              · exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
              · rw [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
            exact mul_le_mul h1 (hC_BV V hV1 p.2) (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
        _ = C_BV * ((ArithmeticFunction.vonMangoldt *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b) := by
            rw [← Finset.sum_mul, mul_comm C_BV, ArithmeticFunction.mul_apply]
            congr 1
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp2_ne : p.2 ≠ 0 := by
              intro h0; have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
              rw [h0, mul_zero] at hprod; omega
            simp [ArithmeticFunction.zeta_apply, hp2_ne]
        _ = C_BV * Real.log (b : ℝ) := by
            rw [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
        _ ≤ C_BV * Real.log (4 * (X : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (Real.log_le_log (Nat.cast_pos.mpr hb1) ?_) (by positivity)
            have : (b : ℝ) ≤ 2 * (X : ℝ) := by
              have : b ≤ 2 * X := le_trans hbn hn_hi.le
              exact_mod_cast this
            linarith
    have h1_le : |((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n| ≤
        C_BV * Real.log (4 * (X : ℝ)) * (n.divisors.card : ℝ) := by
      rw [ArithmeticFunction.mul_apply]
      calc |∑ p ∈ n.divisorsAntidiagonal,
              ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1) * G p.2|
          ≤ ∑ p ∈ n.divisorsAntidiagonal,
              |((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1) * G p.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (C_BV * Real.log (4 * (X : ℝ))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
            have hp1_ne : p.1 ≠ 0 := fun h0 => hn0 (by rw [← hprod, h0, zero_mul])
            have hp2_ne : p.2 ≠ 0 := fun h0 => hn0 (by rw [← hprod, h0, mul_zero])
            have hp2_le : p.2 ≤ n := Nat.le_of_dvd hn1 ⟨p.1, by rw [mul_comm, hprod]⟩
            simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
              if_neg hp1_ne, Nat.cast_one]
            rw [abs_mul, abs_one, one_mul]
            exact hG_div p.2 (Nat.one_le_iff_ne_zero.mpr hp2_ne) hp2_le
        _ = C_BV * Real.log (4 * (X : ℝ)) * (n.divisors.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq_card_divisors hn0,
              mul_comm]
    have h2_le : |((ArithmeticFunction.log * jetClearedMoebius V) n)| ≤
        C_BV * Real.log (4 * (X : ℝ)) * (n.divisors.card : ℝ) := by
      rw [ArithmeticFunction.mul_apply]
      calc |∑ p ∈ n.divisorsAntidiagonal,
              ArithmeticFunction.log p.1 * jetClearedMoebius V p.2|
          ≤ ∑ p ∈ n.divisorsAntidiagonal,
              |ArithmeticFunction.log p.1 * jetClearedMoebius V p.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (Real.log (4 * (X : ℝ)) * C_BV) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
            have hp1_ne : p.1 ≠ 0 := fun h0 => hn0 (by rw [← hprod, h0, zero_mul])
            have hp1_1 : 1 ≤ p.1 := Nat.one_le_iff_ne_zero.mpr hp1_ne
            have hp1_le : p.1 ≤ n := Nat.le_of_dvd hn1 ⟨p.2, hprod.symm⟩
            rw [abs_mul, ArithmeticFunction.log_apply,
              abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp1_1))]
            have hlog_le : Real.log (p.1 : ℝ) ≤ Real.log (4 * (X : ℝ)) := by
              refine Real.log_le_log (Nat.cast_pos.mpr hp1_1) ?_
              have : (p.1 : ℝ) ≤ 2 * (X : ℝ) := by
                have : p.1 ≤ 2 * X := le_trans hp1_le hn_hi.le
                exact_mod_cast this
              linarith
            exact mul_le_mul hlog_le (hC_BV V hV1 p.2) (abs_nonneg _)
              (le_trans (Real.log_nonneg (Nat.one_le_cast.mpr hp1_1)) hlog_le)
        _ = C_BV * Real.log (4 * (X : ℝ)) * (n.divisors.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq_card_divisors hn0]
            ring
    dsimp only [a_I]
    calc |-(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n) +
            ((ArithmeticFunction.log * jetClearedMoebius V) n)|
        ≤ |((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n| +
            |((ArithmeticFunction.log * jetClearedMoebius V) n)| := by
          simpa only [abs_neg] using
            abs_add_le (-(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n))
              (((ArithmeticFunction.log * jetClearedMoebius V) n))
      _ ≤ 2 * C_BV * Real.log (4 * (X : ℝ)) * (n.divisors.card : ℝ) := by linarith
  -- 2. Rewrite `jetClearedDyadicTypeIMode` as an `mvExp` sum over `ι := Finset.Ico X (2 * X)`:
  let u_freq : (Finset.Ico X (2 * X)) → ℝ := fun r =>
    (k₀ : ℝ) * Real.log ((r : ℕ) : ℝ) / (2 * Real.pi)
  let c_coeff : (Finset.Ico X (2 * X)) → ℂ := fun r =>
    (((a_I (r : ℕ) * (((r : ℕ) : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)
  have hexp_eq : ∀ t : ℝ,
      jetClearedDyadicTypeIMode U V
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X =
      ∑ r : Finset.Ico X (2 * X),
        c_coeff r * GaloisForLFunctions.HTGeometry.mvExp (u_freq r) t := by
    intro t
    set s_t : ℂ := ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
    rw [Finset.sum_coe_sort (Finset.Ico X (2 * X))
      (fun n => ((a_I n * ((n : ℝ) ^ (-(2 * σ))) : ℝ) : ℂ) *
        GaloisForLFunctions.HTGeometry.mvExp ((k₀ : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) t)]
    unfold jetClearedDyadicTypeIMode
    have hassoc : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * jetClearedMoebius V =
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G := mul_assoc _ _ _
    simp_rw [hassoc]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hX1 (Finset.mem_Ico.mp hn).1)
    have hnc_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have hcpow : (n : ℂ) ^ (-s_t) =
        (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) *
          GaloisForLFunctions.HTGeometry.mvExp ((k₀ : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) t := by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hnc_ne,
        ← Complex.ofReal_log hn_pos.le]
      have hexp_split : -s_t * (Real.log (n : ℝ) : ℂ) =
          ((Real.log (n : ℝ) * (-(2 * σ)) : ℝ) : ℂ) +
            (2 * Real.pi * Complex.I *
              ((((k₀ : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)) * (t : ℂ) := by
        dsimp only [s_t]
        push_cast
        field_simp [Real.pi_ne_zero]
        ring
      rw [mul_comm (Real.log (n : ℝ) : ℂ) (-s_t), hexp_split, Complex.exp_add,
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos]
      rfl
    rw [hcpow]
    dsimp only [a_I]
    push_cast
    ring
  -- 3. Pairwise gap `D := 1 / (4 * π * X)`:
  set D : ℝ := 1 / (4 * Real.pi * (X : ℝ))
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hsep : ∀ r₁ r₂ : Finset.Ico X (2 * X), r₁ ≠ r₂ → D ≤ |u_freq r₁ - u_freq r₂| := by
    intro r₁ r₂ hne
    have hnat_ne : (r₁ : ℕ) ≠ (r₂ : ℕ) := fun h => hne (Subtype.ext h)
    obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Ico.mp r₁.2
    obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Ico.mp r₂.2
    have hlog_gap : 1 / (2 * (X : ℝ)) ≤ |Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hnat_ne with hlt | hgt
      · rw [abs_sub_comm]
        exact (log_sub_log_ge_inv_two_mul hX1 h1_lo hlt h2_hi).trans (le_abs_self _)
      · exact (log_sub_log_ge_inv_two_mul hX1 h2_lo hgt h1_hi).trans (le_abs_self _)
    have hdiff : |u_freq r₁ - u_freq r₂| =
        (|(k₀ : ℝ)| / (2 * Real.pi)) * |Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)| := by
      dsimp only [u_freq]
      rw [show (k₀ : ℝ) * Real.log ((r₁ : ℕ) : ℝ) / (2 * Real.pi) -
            (k₀ : ℝ) * Real.log ((r₂ : ℕ) : ℝ) / (2 * Real.pi) =
          ((k₀ : ℝ) / (2 * Real.pi)) * (Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)) by ring,
        abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [hdiff]
    calc D = (1 / (2 * Real.pi)) * (1 / (2 * (X : ℝ))) := by dsimp only [D]; ring
      _ ≤ (|(k₀ : ℝ)| / (2 * Real.pi)) * |Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)| :=
          mul_le_mul (div_le_div_of_nonneg_right hk0_ge1 (by positivity))
            hlog_gap (by positivity) (by positivity)
  -- 4. Apply `interval_integral_normSq_expSum_le` on `[-T, -T + 2 * T]`:
  have hmv := GaloisForLFunctions.HTGeometry.interval_integral_normSq_expSum_le
    u_freq c_coeff (a := -T) (ℓ := 2 * T) hD_pos hsep
  rw [show -T + 2 * T = T by ring] at hmv
  simp_rw [← hexp_eq] at hmv
  -- 5. Bound `∑ r, ‖c_coeff r‖ ^ 2 ≤ 64 * C_BV ^ 2 * (log(4 X)) ^ 5 * X ^ (1 - 4 * σ)`:
  have hpow_2σ_sq : ((X : ℝ) ^ (-(2 * σ))) ^ 2 = (X : ℝ) ^ (-(4 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
  have hsum_coeff :
      (∑ r : Finset.Ico X (2 * X), ‖c_coeff r‖ ^ 2) ≤
        64 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ) := by
    rw [Finset.sum_coe_sort (Finset.Ico X (2 * X))
      (fun n => ‖(((a_I n * ((n : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)‖ ^ 2)]
    have hpt_c : ∀ n ∈ Finset.Ico X (2 * X),
        ‖(((a_I n * ((n : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)‖ ^ 2 ≤
          (4 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(4 * σ))) *
            (n.divisors.card : ℝ) ^ 2 := by
      intro n hn
      have hn_ge : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
      have hn_rpow : (n : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) :=
        Real.rpow_le_rpow_of_nonpos hX_pos hn_ge (by linarith)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      have hprod_le : |a_I n| * (n : ℝ) ^ (-(2 * σ)) ≤
          (2 * C_BV * Real.log (4 * (X : ℝ)) * (n.divisors.card : ℝ)) * (X : ℝ) ^ (-(2 * σ)) :=
        mul_le_mul (haI_le n hn) hn_rpow (by positivity)
          (le_trans (abs_nonneg _) (haI_le n hn))
      have hsq := pow_le_pow_left₀ (by positivity) hprod_le 2
      refine hsq.trans_eq ?_
      rw [mul_pow, hpow_2σ_sq]; ring
    have hsub_Icc : Finset.Ico X (2 * X) ⊆ Finset.Icc 1 (2 * X) := fun n hn => by
      have h := Finset.mem_Ico.mp hn
      exact Finset.mem_Icc.mpr ⟨le_trans hX1 h.1, h.2.le⟩
    have hdiv_sq :
        (∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ) ^ 2) ≤
          16 * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3 := by
      have h1 : (∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ) ^ 2) ≤
          ∑ n ∈ Finset.Icc 1 (2 * X), (n.divisors.card : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => sq_nonneg _
      have h2 := _root_.RHTower.Sieve.sum_card_divisors_sq_le (2 * X)
      have hinv := invSum_two_mul_le_two_mul_log_four_mul hX2
      have hinv3 : _root_.RHTower.Sieve.invSum (2 * X) ^ 3 ≤ (2 * Real.log (4 * (X : ℝ))) ^ 3 :=
        pow_le_pow_left₀ (_root_.RHTower.Sieve.invSum_nonneg _) hinv 3
      calc (∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ) ^ 2)
          ≤ ((2 * X : ℕ) : ℝ) * _root_.RHTower.Sieve.invSum (2 * X) ^ 3 := h1.trans h2
        _ ≤ ((2 * X : ℕ) : ℝ) * (2 * Real.log (4 * (X : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_left hinv3 (Nat.cast_nonneg _)
        _ = 16 * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3 := by push_cast; ring
    have hX_comb : (X : ℝ) ^ (-(4 * σ)) * (X : ℝ) = (X : ℝ) ^ (1 - 4 * σ) := by
      rw [show (1 : ℝ) - 4 * σ = -(4 * σ) + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
    calc (∑ n ∈ Finset.Ico X (2 * X), ‖(((a_I n * ((n : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)‖ ^ 2)
        ≤ ∑ n ∈ Finset.Ico X (2 * X),
            (4 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(4 * σ))) *
              (n.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum hpt_c
      _ = (4 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(4 * σ))) *
            ∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(4 * σ))) *
            (16 * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_left hdiv_sq (by positivity)
      _ = 64 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 5 * ((X : ℝ) ^ (-(4 * σ)) * (X : ℝ)) := by ring
      _ = 64 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ) := by rw [hX_comb]
  have h26 : 26 / (Real.pi * D) = 104 * (X : ℝ) := by
    dsimp only [D]; field_simp [Real.pi_ne_zero, hX_pos.ne']; try ring
  rw [h26] at hmv
  refine hmv.trans ?_
  calc (2 * T + 104 * (X : ℝ)) * (∑ r : Finset.Ico X (2 * X), ‖c_coeff r‖ ^ 2)
      ≤ (104 * (T + (X : ℝ))) *
          (64 * C_BV ^ 2 * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ)) :=
        mul_le_mul (by linarith) hsum_coeff
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (T + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
        dsimp only [C_MV]; ring

/-- **Unconditional (`ζ`-free) growing-clock Type-I mean-square vanishing across
`θ ∈ [0, 1 - (u + v)) ∪ (2α, ∞)` whenever `u + v < 1 - (3 / 2) α`
(`0 < σ < 1 / 2`, `0 ≤ α < 1 / 2`, `k₀ ≠ 0`):**
covers the **entire half-line `θ ∈ [0, ∞)`** whenever `u + v < 1 - 2α`, and covers all
`0 ≤ θ < 7 / 9` across all `0 ≤ α < 1 / 2` at fixed `u = v = 1 / 9`. -/
theorem zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_em2
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (hα_half : α < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - (3 / 2 : ℝ) * α)
    (hθ0 : 0 ≤ θ) (hθ_reg : θ < 1 - (u + v) ∨ 2 * α < θ) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
  obtain ⟨C_hyb2, hChyb_pos, hChyb⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_em2 hσ0 hσ1
  obtain ⟨C_MV, hCMV_pos, hCMV⟩ := integral_normSq_jetClearedDyadicTypeIMode_le_allHeight hσ0
  have hk0_ge1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk₀
  have hk0_pos : 0 < |(k₀ : ℝ)| := lt_of_lt_of_le zero_lt_one hk0_ge1
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hlog6_div : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
    intro δ hδ
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < δ / 6)).tendsto_div_nhds_zero.comp
      h4).pow 6).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 6 ≠ 0), mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 6)) 6,
      ← Real.rpow_mul (by positivity), show δ / 6 * (6 : ℕ) = δ by push_cast; ring,
      Real.mul_rpow (by norm_num) hX_pos.le]
    have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
    field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
  have hlim_32 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  set δ₁ : ℝ := (4 / 3 : ℝ) * (1 - (3 / 2 : ℝ) * α - (u + v))
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith
  rcases hθ_reg with hθ_low | hθ_high
  · -- Branch 1: `θ < 1 - (u + v)` (entire window `[-X^θ, X^θ]` lies inside Kuzmin–Landau cone).
    have hmaj : Tendsto (fun X : ℕ => C_hyb2 ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ₁))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hlog6_div hδ₁_pos).const_mul (C_hyb2 ^ 2)
    have hlim_T : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v) - θ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2] with X _
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
      unfold jetClearedTypeIGrowingClockMeanSq
      exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2, hlim_32.eventually_ge_atTop 32,
          hlim_T.eventually_ge_atTop (24 * |(k₀ : ℝ)| / Real.pi)]
        with X hX2 hX32 hXT
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      set T_X : ℝ := (X : ℝ) ^ θ
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have hT_pos : 0 < T_X := Real.rpow_pos_of_pos hX_pos θ
      have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
        dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
      have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
        dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
      have hUV_pos : (0 : ℝ) < ((U_X * V_X : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
      have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
        rw [Nat.cast_mul, Real.rpow_add hX_pos]
        exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
      have h32UV : 32 * U_X * V_X ≤ X := by
        have hr : ((32 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast
          calc (32 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
              = (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
                mul_le_mul hX32 hUV_rpow (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
        exact Nat.cast_le.mp hr
      have hT_band : |(k₀ : ℝ)| * T_X ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
        have h1 : (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
          calc (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ))
              ≤ (X : ℝ) ^ (1 - (u + v) - θ) * ((X : ℝ) ^ θ * (X : ℝ) ^ (u + v)) :=
                mul_le_mul hXT (mul_le_mul_of_nonneg_left hUV_rpow hT_pos.le)
                  (by positivity) (by positivity)
            _ = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
                  show 1 - (u + v) - θ + (θ + (u + v)) = 1 by ring, Real.rpow_one]
        have h2 := (div_le_iff₀ Real.pi_pos).mp (by
          calc (24 * |(k₀ : ℝ)| * (T_X * ((U_X * V_X : ℕ) : ℝ))) / Real.pi
              = (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ)) := by ring
            _ ≤ (X : ℝ) := h1)
        calc |(k₀ : ℝ)| * T_X
            ≤ ((Real.pi / 24) * (X : ℝ)) / ((U_X * V_X : ℕ) : ℝ) :=
              (le_div_iff₀ hUV_pos).mpr (by linarith)
          _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by ring
      let g_sq (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIMode U_X V_X
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      have hg_cont : Continuous g_sq := by
        dsimp only [g_sq]
        have hfun : ∀ t : ℝ,
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          intro t; push_cast; ring
        simp_rw [hfun]
        have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
          (continuous_const.mul continuous_id).neg
        exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
          (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
      have hpt_t : ∀ t ∈ Set.Icc (-T_X) T_X,
          g_sq t ≤ C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
            (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) := by
        intro t ht
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hk0_pos.le).trans hT_band
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hChyb ω (le_max_left 1 _) (le_max_left 1 _) h32UV hω_hi
        have hUV_23 : (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) := by
          calc (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
              ≤ ((X : ℝ) ^ (u + v)) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hUV_rpow (by norm_num)
            _ = (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) := by
                rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
        have hb' : ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
            C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ ((1 / 3 : ℝ) - 2 * σ + (2 / 3 : ℝ) * (u + v)) := by
          refine hb.trans ?_
          calc C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
              ≤ C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                  (X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) :=
                mul_le_mul_of_nonneg_left hUV_23 (by positivity)
            _ = C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                  ((X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v))) := by ring
            _ = C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                  (X : ℝ) ^ ((1 / 3 : ℝ) - 2 * σ + (2 / 3 : ℝ) * (u + v)) := by
                rw [← Real.rpow_add hX_pos]
        dsimp only [g_sq]; rw [hs_eq]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ _),
          ← Real.rpow_mul hX_pos.le]
        congr 1; congr 1; push_cast; ring
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
        (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const hpt_t
      rw [intervalIntegral.integral_const, smul_eq_mul, show T_X - (-T_X) = 2 * T_X by ring] at hm
      have hms_le : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X ≤
          C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
            (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) := by
        unfold jetClearedTypeIGrowingClockMeanSq
        calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t
            ≤ (1 / (2 * T_X)) *
                ((2 * T_X) * (C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
                  (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)))) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
                (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) := by
              field_simp [hT_pos.ne']
      have hexp_eq :
          (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) =
          1 / (X : ℝ) ^ δ₁ := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ₁), ← Real.rpow_neg hX_pos.le]
        congr 1; dsimp only [δ₁]; ring
      calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X
          ≤ (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
              (C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
                (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v))) :=
            mul_le_mul_of_nonneg_left hms_le (Real.rpow_nonneg hX_pos.le _)
        _ = C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
                (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v))) := by ring
        _ = C_hyb2 ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ₁) := by
            rw [hexp_eq]; ring
  · -- Branch 2: `2 * α < θ` (split at `B₀ = min(X^θ, T₀)` and close `|t| ≥ T₀` by Montgomery–Vaughan).
    set δ₂ : ℝ := min (min δ₁ (1 - 2 * α)) (min (θ - 2 * α) (1 - 2 * α + θ - (u + v)))
    have hδ₂_pos : 0 < δ₂ := lt_min (lt_min hδ₁_pos (by linarith))
      (lt_min (by linarith) (by linarith))
    set C_tot : ℝ := C_hyb2 ^ 2 + 2 * C_MV + 432 / Real.pi
    have hmaj : Tendsto (fun X : ℕ => C_tot * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ₂))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hlog6_div hδ₂_pos).const_mul C_tot
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2] with X _
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
      unfold jetClearedTypeIGrowingClockMeanSq
      exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2, hlim_32.eventually_ge_atTop 32]
        with X hX2 hX32
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      set T_X : ℝ := (X : ℝ) ^ θ
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hX_ge1 hθ0
      have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
      have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
        have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by
          have := Real.exp_one_lt_d9
          have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
          linarith
        have h := Real.log_le_log (Real.exp_pos 1) hexp
        rwa [Real.log_exp] at h
      set L : ℝ := Real.log (4 * (X : ℝ))
      have hL5_le_L6 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hlog_ge1 (by omega)
      have h1_le_L6 : 1 ≤ L ^ 6 := one_le_pow₀ hlog_ge1
      have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
        dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
      have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
        dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
      have hUV_pos : (0 : ℝ) < ((U_X * V_X : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
      have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
        rw [Nat.cast_mul, Real.rpow_add hX_pos]
        exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
      have h32UV : 32 * U_X * V_X ≤ X := by
        have hr : ((32 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast
          calc (32 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
              = (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
                mul_le_mul hX32 hUV_rpow (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
        exact Nat.cast_le.mp hr
      set T₀ : ℝ := (Real.pi / (24 * |(k₀ : ℝ)|)) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ))
      have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
      set B₀ : ℝ := min T_X T₀
      have hB₀_pos : 0 < B₀ := lt_min hT_pos hT₀_pos
      have hB₀_le_T : B₀ ≤ T_X := min_le_left _ _
      have hB₀_le_T₀ : B₀ ≤ T₀ := min_le_right _ _
      let g_sq (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIMode U_X V_X
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      let g_I (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIMode U_X V_X
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      let g_sm (t : ℝ) : ℝ :=
        ‖CriticalBorn.dyadicSmoothMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      have hfun_s : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
        (continuous_const.mul continuous_id).neg
      have hg_cont : Continuous g_sq := by
        dsimp only [g_sq]; simp_rw [hfun_s]
        exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
          (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
      have hgI_cont : Continuous g_I := by
        dsimp only [g_I]; simp_rw [hfun_s]
        exact ((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.norm).pow 2
      have hgsm_cont : Continuous g_sm := by
        dsimp only [g_sm]; simp_rw [hfun_s]
        exact ((continuous_dyadicSmoothMode_line hσ1 hω_c hX1).norm).pow 2
      -- Core integral on `[-B₀, B₀]`:
      have hcore :
          (∫ t in (-B₀)..B₀, g_sq t) ≤
            (2 * T_X) * (C_hyb2 ^ 2 * L ^ 6 *
              (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v))) := by
        have hpt_b : ∀ t ∈ Set.Icc (-B₀) B₀,
            g_sq t ≤ C_hyb2 ^ 2 * L ^ 6 *
              (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) := by
          intro t ht
          set ω : ℝ := -((k₀ : ℝ) * t)
          have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
            dsimp only [ω]; rw [abs_neg, abs_mul]
            calc |(k₀ : ℝ)| * |t| ≤ |(k₀ : ℝ)| * T₀ :=
                  mul_le_mul_of_nonneg_left ((abs_le.mpr ht).trans hB₀_le_T₀) hk0_pos.le
              _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
                  dsimp only [T₀]; field_simp [hk0_pos.ne']
          have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
            dsimp only [ω]; push_cast; ring
          have hb := hChyb ω (le_max_left 1 _) (le_max_left 1 _) h32UV hω_hi
          have hUV_23 : (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) := by
            calc (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
                ≤ ((X : ℝ) ^ (u + v)) ^ (2 / 3 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hUV_rpow (by norm_num)
              _ = (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) := by
                  rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
          have hb' : ‖jetClearedDyadicTypeIMode U_X V_X
                (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
              CriticalBorn.dyadicSmoothMode
                (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
              C_hyb2 * L ^ 3 * (X : ℝ) ^ ((1 / 3 : ℝ) - 2 * σ + (2 / 3 : ℝ) * (u + v)) := by
            refine hb.trans ?_
            calc C_hyb2 * L ^ 3 * (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U_X * V_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
                ≤ C_hyb2 * L ^ 3 * (X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v)) :=
                  mul_le_mul_of_nonneg_left hUV_23 (by positivity)
              _ = C_hyb2 * L ^ 3 * ((X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ ((2 / 3 : ℝ) * (u + v))) := by
                  ring
              _ = C_hyb2 * L ^ 3 * (X : ℝ) ^ ((1 / 3 : ℝ) - 2 * σ + (2 / 3 : ℝ) * (u + v)) := by
                  rw [← Real.rpow_add hX_pos]
          dsimp only [g_sq]; rw [hs_eq]
          refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
          rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ _),
            ← Real.rpow_mul hX_pos.le]
          congr 1; congr 1; push_cast; ring
        have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -B₀ ≤ B₀)
          (hg_cont.intervalIntegrable (-B₀) B₀) intervalIntegrable_const hpt_b
        rw [intervalIntegral.integral_const, smul_eq_mul, show B₀ - (-B₀) = 2 * B₀ by ring] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      -- Total integral on `[-T_X, T_X]`:
      have htot_int :
          (∫ t in (-T_X)..T_X, g_sq t) ≤
            (2 * T_X) * (C_hyb2 ^ 2 * L ^ 6 *
                (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v))) +
              2 * C_MV * L ^ 6 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) +
              (864 / Real.pi) * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
        by_cases hT_le : T_X ≤ T₀
        · have hBT : B₀ = T_X := min_eq_left hT_le
          rw [hBT] at hcore
          have hpad1 : 0 ≤ 2 * C_MV * L ^ 6 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
            positivity
          have hpad2 : 0 ≤ (864 / Real.pi) * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
            positivity
          linarith only [hcore, hpad1, hpad2]
        · have hT₀_lt : T₀ < T_X := not_le.mp hT_le
          have hB_eq : B₀ = T₀ := min_eq_right hT₀_lt.le
          rw [hB_eq] at hcore
          -- Pointwise `g_sq t ≤ 2 * g_I t + 2 * g_sm t`:
          have hpt_split : ∀ t : ℝ, g_sq t ≤ 2 * g_I t + 2 * g_sm t := fun t => by
            dsimp only [g_sq, g_I, g_sm]
            have htri := norm_sub_le
              (jetClearedDyadicTypeIMode U_X V_X
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X)
              (CriticalBorn.dyadicSmoothMode
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            have h2 : 0 ≤ (‖jetClearedDyadicTypeIMode U_X V_X
                  (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ -
                ‖CriticalBorn.dyadicSmoothMode
                  (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖) ^ 2 := sq_nonneg _
            linarith
          -- Smooth mode bound `g_sm t ≤ (9 * X^{2 - 4σ} / |k₀|²) * (t ^ 2)⁻¹` for `|t| ≥ T₀`:
          have hpow_1m2σ_sq : ((X : ℝ) ^ (1 - 2 * σ)) ^ 2 = (X : ℝ) ^ (2 - 4 * σ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
          have hsm_pt : ∀ {t : ℝ}, T₀ ≤ |t| →
              g_sm t ≤ (9 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * (t ^ 2)⁻¹ := by
            intro t ht_lo
            have ht_abs_pos : 0 < |t| := lt_of_lt_of_le hT₀_pos ht_lo
            set ω : ℝ := -((k₀ : ℝ) * t)
            have hω_abs : |ω| = |(k₀ : ℝ)| * |t| := by dsimp only [ω]; rw [abs_neg, abs_mul]
            have hω_pos : 0 < |ω| := by rw [hω_abs]; positivity
            have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
                (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
              dsimp only [ω]; push_cast; ring
            set s_ω : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
            have hden_ge : |ω| ≤ ‖1 - s_ω‖ := by
              have h := Complex.abs_im_le_norm (1 - s_ω)
              have him : (1 - s_ω).im = -ω := by simp [s_ω]
              rwa [him, abs_neg] at h
            have hnum2_le : ‖(2 : ℂ) ^ (1 - s_ω) - 1‖ ≤ 3 := by
              have htri := norm_sub_le ((2 : ℂ) ^ (1 - s_ω)) 1
              have h2_norm : ‖(2 : ℂ) ^ (1 - s_ω)‖ = (2 : ℝ) ^ (1 - 2 * σ) := by
                rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
                  Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re,
                  Complex.one_re, show s_ω.re = 2 * σ by simp [s_ω]]
              rw [h2_norm, norm_one] at htri
              have h2_le : (2 : ℝ) ^ (1 - 2 * σ) ≤ 2 := by
                calc (2 : ℝ) ^ (1 - 2 * σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                  _ = 2 := Real.rpow_one 2
              linarith only [htri, h2_le]
            have hX_norm : ‖(X : ℂ) ^ (1 - s_ω)‖ = (X : ℝ) ^ (1 - 2 * σ) := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
                Complex.sub_re, Complex.one_re, show s_ω.re = 2 * σ by simp [s_ω]]
            have hsm_norm : ‖CriticalBorn.dyadicSmoothMode s_ω X‖ ≤
                3 * (X : ℝ) ^ (1 - 2 * σ) / |ω| := by
              unfold CriticalBorn.dyadicSmoothMode
              rw [norm_div, norm_mul, hX_norm]
              exact (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hnum2_le (Real.rpow_nonneg hX_pos.le _))
                (norm_nonneg _)).trans
                (div_le_div_of_nonneg_left (by positivity) hω_pos hden_ge)
            dsimp only [g_sm]; rw [hs_eq]
            refine (pow_le_pow_left₀ (norm_nonneg _) hsm_norm 2).trans_eq ?_
            rw [div_pow, mul_pow, hpow_1m2σ_sq, hω_abs, mul_pow, sq_abs t]
            field_simp [hk0_pos.ne']; try ring
          have hinv_r : (∫ t in T₀..T_X, (t ^ 2)⁻¹) ≤ T₀⁻¹ := by
            have hd : ∀ t ∈ Set.uIcc T₀ T_X, HasDerivAt (fun u : ℝ => -(u⁻¹)) ((t ^ 2)⁻¹) t := by
              intro t ht; rw [Set.uIcc_of_le hT₀_lt.le] at ht
              exact ((hasDerivAt_inv (lt_of_lt_of_le hT₀_pos ht.1).ne').neg).congr_deriv (neg_neg _)
            have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume T₀ T_X :=
              ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
                rw [Set.uIcc_of_le hT₀_lt.le] at ht
                exact pow_ne_zero 2 (lt_of_lt_of_le hT₀_pos ht.1).ne').intervalIntegrable
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
            have : 0 ≤ T_X⁻¹ := inv_nonneg.mpr hT_pos.le
            linarith
          have hinv_l : (∫ t in (-T_X)..(-T₀), (t ^ 2)⁻¹) ≤ T₀⁻¹ := by
            have hd : ∀ t ∈ Set.uIcc (-T_X) (-T₀), HasDerivAt (fun u : ℝ => -(u⁻¹)) ((t ^ 2)⁻¹) t := by
              intro t ht; rw [Set.uIcc_of_le (neg_le_neg hT₀_lt.le)] at ht
              exact ((hasDerivAt_inv
                (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hT₀_pos)).ne).neg).congr_deriv (neg_neg _)
            have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (-T_X) (-T₀) :=
              ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
                rw [Set.uIcc_of_le (neg_le_neg hT₀_lt.le)] at ht
                exact pow_ne_zero 2
                  (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hT₀_pos)).ne).intervalIntegrable
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci, inv_neg, neg_neg,
              inv_neg, neg_neg]
            have : 0 ≤ T_X⁻¹ := inv_nonneg.mpr hT_pos.le
            linarith
          have hsm_r : (∫ t in T₀..T_X, g_sm t) ≤
              (9 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * T₀⁻¹ := by
            have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume T₀ T_X :=
              ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
                rw [Set.uIcc_of_le hT₀_lt.le] at ht
                exact pow_ne_zero 2 (lt_of_lt_of_le hT₀_pos ht.1).ne').intervalIntegrable
            have hm := intervalIntegral.integral_mono_on (μ := volume) hT₀_lt.le
              (hgsm_cont.intervalIntegrable T₀ T_X) (hci.const_mul _)
              (fun t ht => hsm_pt (ht.1.trans (le_abs_self t)))
            rw [intervalIntegral.integral_const_mul] at hm
            exact hm.trans (mul_le_mul_of_nonneg_left hinv_r (by positivity))
          have hsm_l : (∫ t in (-T_X)..(-T₀), g_sm t) ≤
              (9 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * T₀⁻¹ := by
            have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (-T_X) (-T₀) :=
              ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
                rw [Set.uIcc_of_le (neg_le_neg hT₀_lt.le)] at ht
                exact pow_ne_zero 2
                  (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hT₀_pos)).ne).intervalIntegrable
            have hm := intervalIntegral.integral_mono_on (μ := volume) (neg_le_neg hT₀_lt.le)
              (hgsm_cont.intervalIntegrable (-T_X) (-T₀)) (hci.const_mul _)
              (fun t ht => by
                have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hT₀_pos)
                exact hsm_pt (by rw [abs_of_neg ht_neg]; linarith [ht.2]))
            rw [intervalIntegral.integral_const_mul] at hm
            exact hm.trans (mul_le_mul_of_nonneg_left hinv_l (by positivity))
          have hT₀_inv :
              (36 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * T₀⁻¹ ≤
                (864 / Real.pi) * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
            have heq : (36 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * T₀⁻¹ =
                (864 / Real.pi) * |(k₀ : ℝ)|⁻¹ *
                  (((X : ℝ) ^ (2 - 4 * σ) / (X : ℝ)) * ((U_X * V_X : ℕ) : ℝ)) := by
              dsimp only [T₀]
              field_simp [hk0_pos.ne', Real.pi_ne_zero, hX_pos.ne', hUV_pos.ne']; try ring
            have hX_div : (X : ℝ) ^ (2 - 4 * σ) / (X : ℝ) = (X : ℝ) ^ (1 - 4 * σ) := by
              calc (X : ℝ) ^ (2 - 4 * σ) / (X : ℝ)
                  = (X : ℝ) ^ (2 - 4 * σ) / (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (X : ℝ) ^ ((2 - 4 * σ) - 1) := (Real.rpow_sub hX_pos _ _).symm
                _ = (X : ℝ) ^ (1 - 4 * σ) := by congr 1; ring
            rw [heq, hX_div]
            calc (864 / Real.pi) * |(k₀ : ℝ)|⁻¹ *
                    ((X : ℝ) ^ (1 - 4 * σ) * ((U_X * V_X : ℕ) : ℝ))
                ≤ (864 / Real.pi) * 1 * ((X : ℝ) ^ (1 - 4 * σ) * (X : ℝ) ^ (u + v)) :=
                  mul_le_mul
                    (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hk0_ge1) (by positivity))
                    (mul_le_mul_of_nonneg_left hUV_rpow (Real.rpow_nonneg hX_pos.le _))
                    (by positivity) (by positivity)
              _ = (864 / Real.pi) * 1 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
                  rw [← Real.rpow_add hX_pos]
              _ ≤ (864 / Real.pi) * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1_le_L6 (by positivity))
                    (Real.rpow_nonneg hX_pos.le _)
          -- Wing integrals of `g_I` are bounded by `∫_{-T_X}^{T_X} g_I`:
          have hI_wings :
              (∫ t in (-T_X)..(-T₀), g_I t) + (∫ t in T₀..T_X, g_I t) ≤
                C_MV * L ^ 6 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
            have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hgI_cont.intervalIntegrable (-T_X) (-T₀)) (hgI_cont.intervalIntegrable (-T₀) T₀)
            have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hgI_cont.intervalIntegrable (-T_X) T₀) (hgI_cont.intervalIntegrable T₀ T_X)
            have hmid_nn : 0 ≤ ∫ t in (-T₀)..T₀, g_I t :=
              intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
            have hmv_all := hCMV (k₀ := k₀) hk₀ U_X (V := V_X) (X := X) (le_max_left 1 _) hX2
              (T := T_X) hT_pos
            have hmv_L6 : C_MV * L ^ 5 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) ≤
                C_MV * L ^ 6 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hL5_le_L6 hCMV_pos.le) (by positivity))
                (Real.rpow_nonneg hX_pos.le _)
            dsimp only [g_I] at hs1 hs2 hmid_nn ⊢
            linarith
          have hi_wl : IntervalIntegrable (fun t : ℝ => 2 * g_I t + 2 * g_sm t)
              volume (-T_X) (-T₀) :=
            ((hgI_cont.const_mul 2).add (hgsm_cont.const_mul 2)).intervalIntegrable (-T_X) (-T₀)
          have hwing_l := intervalIntegral.integral_mono_on (μ := volume) (neg_le_neg hT₀_lt.le)
            (hg_cont.intervalIntegrable (-T_X) (-T₀)) hi_wl (fun t _ => hpt_split t)
          rw [intervalIntegral.integral_add ((hgI_cont.const_mul 2).intervalIntegrable _ _)
              ((hgsm_cont.const_mul 2).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hwing_l
          have hi_wr : IntervalIntegrable (fun t : ℝ => 2 * g_I t + 2 * g_sm t)
              volume T₀ T_X :=
            ((hgI_cont.const_mul 2).add (hgsm_cont.const_mul 2)).intervalIntegrable T₀ T_X
          have hwing_r := intervalIntegral.integral_mono_on (μ := volume) hT₀_lt.le
            (hg_cont.intervalIntegrable T₀ T_X) hi_wr (fun t _ => hpt_split t)
          rw [intervalIntegral.integral_add ((hgI_cont.const_mul 2).intervalIntegrable _ _)
              ((hgsm_cont.const_mul 2).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hwing_r
          have hs_adj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable (-T_X) (-T₀)) (hg_cont.intervalIntegrable (-T₀) T₀)
          have hs_adj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable (-T_X) T₀) (hg_cont.intervalIntegrable T₀ T_X)
          have h36_eq :
              2 * (9 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2 * T₀⁻¹) +
                2 * (9 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2 * T₀⁻¹) =
              36 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2 * T₀⁻¹ := by ring
          linarith only [hcore, hwing_l, hwing_r, hsm_l, hsm_r, hI_wings, hT₀_inv,
            hs_adj1, hs_adj2, h36_eq]
      -- Divide `htot_int` by `2 * T_X` and multiply by `X^{-(2(1 - 2σ - α))}`:
      have hr1 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) ≤
          1 / (X : ℝ) ^ δ₂ := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ₂), ← Real.rpow_neg hX_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
        have hle : δ₂ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        dsimp only [δ₁] at hle; linarith
      have hr2 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ) ≤
          1 / (X : ℝ) ^ δ₂ := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ₂), ← Real.rpow_neg hX_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
        have hle : δ₂ ≤ 1 - 2 * α := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have hr3 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) / T_X) ≤
          1 / (X : ℝ) ^ δ₂ := by
        dsimp only [T_X]
        have hcomb : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) / (X : ℝ) ^ θ) =
            (X : ℝ) ^ (2 * α - θ) := by
          conv_lhs => rw [show (X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) =
            (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (1 - 4 * σ) by rw [Real.rpow_one]]
          rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]
          congr 1; ring
        rw [hcomb, one_div ((X : ℝ) ^ δ₂), ← Real.rpow_neg hX_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
        have hle : δ₂ ≤ θ - 2 * α := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hr4 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            ((X : ℝ) ^ (1 - 4 * σ + (u + v)) / T_X) ≤
          1 / (X : ℝ) ^ δ₂ := by
        dsimp only [T_X]
        rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ₂), ← Real.rpow_neg hX_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
        have hle : δ₂ ≤ 1 - 2 * α + θ - (u + v) := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hms_div :
          jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X ≤
            C_hyb2 ^ 2 * L ^ 6 * (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) +
              C_MV * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ) +
              C_MV * L ^ 6 * ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) / T_X) +
              (432 / Real.pi) * L ^ 6 * ((X : ℝ) ^ (1 - 4 * σ + (u + v)) / T_X) := by
        unfold jetClearedTypeIGrowingClockMeanSq
        have hm := mul_le_mul_of_nonneg_left htot_int (by positivity : 0 ≤ 1 / (2 * T_X))
        refine hm.trans (le_of_eq ?_)
        field_simp [hT_pos.ne', Real.pi_ne_zero]; try ring
      have hmul := mul_le_mul_of_nonneg_left hms_div
        (Real.rpow_nonneg hX_pos.le (-(2 * (1 - 2 * σ - α))))
      refine hmul.trans ?_
      have hm1 := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ C_hyb2 ^ 2 * L ^ 6)
      have hm2 := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ C_MV * L ^ 6)
      have hm3 := mul_le_mul_of_nonneg_left hr3 (by positivity : 0 ≤ C_MV * L ^ 6)
      have hm4 := mul_le_mul_of_nonneg_left hr4 (by positivity : 0 ≤ (432 / Real.pi) * L ^ 6)
      have hlhs_rew :
          (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            (C_hyb2 ^ 2 * L ^ 6 * (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v)) +
              C_MV * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ) +
              C_MV * L ^ 6 * ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) / T_X) +
              (432 / Real.pi) * L ^ 6 * ((X : ℝ) ^ (1 - 4 * σ + (u + v)) / T_X)) =
          (C_hyb2 ^ 2 * L ^ 6) *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
                (X : ℝ) ^ ((2 / 3 : ℝ) - 4 * σ + (4 / 3 : ℝ) * (u + v))) +
            (C_MV * L ^ 6) * ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ)) +
            (C_MV * L ^ 6) *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) / T_X)) +
            ((432 / Real.pi) * L ^ 6) *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * ((X : ℝ) ^ (1 - 4 * σ + (u + v)) / T_X)) := by
        ring
      rw [hlhs_rew]
      have hrew_r :
          C_tot * (L ^ 6 / (X : ℝ) ^ δ₂) =
          (C_hyb2 ^ 2 * L ^ 6) * (1 / (X : ℝ) ^ δ₂) +
            (C_MV * L ^ 6) * (1 / (X : ℝ) ^ δ₂) +
            (C_MV * L ^ 6) * (1 / (X : ℝ) ^ δ₂) +
            ((432 / Real.pi) * L ^ 6) * (1 / (X : ℝ) ^ δ₂) := by
        dsimp only [C_tot]; ring
      dsimp only [L] at hm1 hm2 hm3 hm4 hrew_r ⊢
      rw [hrew_r]
      linarith

/-! ### Part 4: All-Bandwidth `θ ∈ [0, ∞)` Full-Mode `↔` Type-II Equivalence and Fixed `X^{1/9}` All-Strip `IsRuler` -/

private lemma fullMode_iff_typeII_of_typeI_vanishing
    {σ α θ u : ℝ} (hσ1 : σ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1) (_hθ0 : 0 ≤ θ) (k₀ : ℤ)
    (hI_zero : Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ))
      atTop (𝓝 0)) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ↔
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2)).and
      (hI_zero.eventually (Iic_mem_nhds zero_lt_one)))
  have hlarge : ∀ X : ℕ, X₁ ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ∧
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        2 * jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) +
          2 * jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ∧
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        2 * fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) +
          2 * jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) := by
    intro X hge U_X
    obtain ⟨⟨hX2, hXu2⟩, hI_le1⟩ := hX₁ X hge
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
    have hUX_lt : U_X < X := by
      have hfl_lt : (⌊(X : ℝ) ^ u⌋₊ : ℝ) < (X : ℝ) := by
        have h1 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
        have h2 : 2 * (X : ℝ) ^ u ≤ (X : ℝ) := by
          calc 2 * (X : ℝ) ^ u ≤ (X : ℝ) ^ (1 - u) * (X : ℝ) ^ u :=
                mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
            _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos, show 1 - u + u = 1 by ring, Real.rpow_one]
        have hu_pos : 0 < (X : ℝ) ^ u := Real.rpow_pos_of_pos hX_pos u
        linarith
      exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
    have hI_bd : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
      have hm := mul_le_mul_of_nonneg_left hI_le1
        (Real.rpow_nonneg hX_pos.le (2 * (1 - 2 * σ - α)))
      rw [mul_one, ← mul_assoc, ← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero,
        one_mul] at hm
      exact hm
    have hfun_s : ∀ t : ℝ,
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      intro t; push_cast; ring
    have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
      (continuous_const.mul continuous_id).neg
    let f_vm (t : ℝ) : ℝ :=
      ‖CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_I (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_II (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    have hc_vm : Continuous f_vm := by
      dsimp only [f_vm]; simp_rw [hfun_s]
      exact (((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_c).1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
    have hc_I : Continuous f_I := by
      dsimp only [f_I]; simp_rw [hfun_s]
      exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
    have hc_II : Continuous f_II := by
      dsimp only [f_II]; simp_rw [hfun_s]
      exact ((continuous_jetClearedMode_pieces hX1 σ hω_c).2.2.norm).pow 2
    have hpt1 : ∀ t ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ), f_vm t ≤ 2 * f_I t + 2 * f_II t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s_t
      have hid : CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X =
          (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) +
            jetClearedDyadicTypeIIMode U_X U_X s_t X := by rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 ≤
        2 * ‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIIMode U_X U_X s_t X‖ ^ 2
      rw [hid]
      have htri := norm_add_le
        (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIIMode U_X U_X s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIIMode U_X U_X s_t X‖) ^ 2 := sq_nonneg _
      linarith
    have hpt2 : ∀ t ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ), f_II t ≤ 2 * f_vm t + 2 * f_I t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s_t
      have hid : jetClearedDyadicTypeIIMode U_X U_X s_t X =
          (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X) -
            (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) := by
        rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖jetClearedDyadicTypeIIMode U_X U_X s_t X‖ ^ 2 ≤
        2 * ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2
      rw [hid]
      have htri := norm_sub_le
        (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖) ^ 2 :=
        sq_nonneg _
      linarith
    have hi1 : IntervalIntegrable (fun t : ℝ => 2 * f_I t + 2 * f_II t)
        volume (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) :=
      ((hc_I.const_mul 2).add (hc_II.const_mul 2)).intervalIntegrable _ _
    have hm1 := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : -((X : ℝ) ^ θ) ≤ (X : ℝ) ^ θ)
      (hc_vm.intervalIntegrable _ _) hi1 hpt1
    rw [intervalIntegral.integral_add ((hc_I.const_mul 2).intervalIntegrable _ _)
        ((hc_II.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm1
    have hi2 : IntervalIntegrable (fun t : ℝ => 2 * f_vm t + 2 * f_I t)
        volume (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) :=
      ((hc_vm.const_mul 2).add (hc_I.const_mul 2)).intervalIntegrable _ _
    have hm2 := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : -((X : ℝ) ^ θ) ≤ (X : ℝ) ^ θ)
      (hc_II.intervalIntegrable _ _) hi2 hpt2
    rw [intervalIntegral.integral_add ((hc_vm.const_mul 2).intervalIntegrable _ _)
        ((hc_I.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm2
    refine ⟨hI_bd, ?_, ?_⟩
    · unfold fullDyadicVonMangoldtGrowingClockMeanSq jetClearedTypeIGrowingClockMeanSq
        jetClearedGrowingClockMeanSq
      have hmul := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 1 / (2 * (X : ℝ) ^ θ))
      dsimp only [f_vm, f_I, f_II] at hmul; linarith
    · unfold fullDyadicVonMangoldtGrowingClockMeanSq jetClearedTypeIGrowingClockMeanSq
        jetClearedGrowingClockMeanSq
      have hmul := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 1 / (2 * (X : ℝ) ^ θ))
      dsimp only [f_vm, f_I, f_II] at hmul; linarith
  constructor
  · rintro ⟨K₂, hK₂_pos, hK₂⟩
    let pad_vm (k : ℕ) : ℝ :=
      |fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ k ((k : ℝ) ^ θ)| *
        (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
    set K_vm : ℝ := 2 * K₂ + 3 + ∑ k ∈ Finset.range X₁, pad_vm k
    refine ⟨K_vm, by
        dsimp only [K_vm]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        positivity,
      fun X hX2 => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hge : X₁ ≤ X
    · obtain ⟨hI_bd, hvm_le, _⟩ := hlarge X hge
      have hII_bd := hK₂ X hX2
      have hK_ge : 2 + 2 * K₂ ≤ K_vm := by dsimp only [K_vm]; linarith
      calc fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ)
          ≤ (2 + 2 * K₂) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by linarith
        _ ≤ K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
        Finset.single_le_sum (f := pad_vm)
          (fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmem
      have hscale : |fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ)| =
          pad_vm X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_vm]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_vm X ≤ K_vm := by dsimp only [K_vm]; linarith
      exact ((le_abs_self _).trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  · rintro ⟨K_vm, hKvm_pos, hKvm⟩
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
      |jetClearedGrowingClockMeanSq σ k₀ U_k U_k k ((k : ℝ) ^ θ)| *
        (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
    set K₂ : ℝ := 2 * K_vm + 3 + ∑ k ∈ Finset.range X₁, pad_II k
    refine ⟨K₂, by
        dsimp only [K₂]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        positivity,
      fun X hX2 => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hge : X₁ ≤ X
    · obtain ⟨hI_bd, _, hII_le⟩ := hlarge X hge
      have hvm_bd := hKvm X hX2
      have hK_ge : 2 * K_vm + 2 ≤ K₂ := by dsimp only [K₂]; linarith
      calc jetClearedGrowingClockMeanSq σ k₀ (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ u⌋₊)
              X ((X : ℝ) ^ θ)
          ≤ (2 * K_vm + 2) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by linarith
        _ ≤ K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
        Finset.single_le_sum (f := pad_II)
          (fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmem
      have hscale : |jetClearedGrowingClockMeanSq σ k₀
            (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ u⌋₊) X ((X : ℝ) ^ θ)| =
          pad_II X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_II]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_II X ≤ K₂ := by dsimp only [K₂]; linarith
      exact ((le_abs_self _).trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))

/-- **Unrestricted all-bandwidth (`∀ θ ≥ 0`, entire half-line `[0, ∞)`) growing-clock `L²`
equivalence between full dyadic von Mangoldt error and pure Type-II
(`0 < σ < 1 / 2`, `0 ≤ α < 1 / 2`, `k₀ ≠ 0`):**
completely removes the upper bandwidth cap `θ < (1 + 4α) / 3`. -/
theorem fullDyadicVonMangoldt_allBandwidth_growingClockMeanSq_iff_typeII
    {σ α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (hα_half : α < 1 / 2)
    (hθ0 : 0 ≤ θ) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - 2 * α) / 3)⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ↔
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  set u : ℝ := (1 - 2 * α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have huv : u + u < 1 - (3 / 2 : ℝ) * α := by dsimp only [u]; linarith
  have hθ_reg : θ < 1 - (u + u) ∨ 2 * α < θ := by
    by_cases h : θ ≤ 2 * α
    · exact Or.inl (by dsimp only [u]; linarith)
    · exact Or.inr (not_le.mp h)
  exact fullMode_iff_typeII_of_typeI_vanishing hσ1 hu0 hu1 hθ0 k₀
    (zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_em2
      hσ0 hσ1 hk₀ hα0 hα_half hu0 hu0 huv hθ0 hθ_reg)

/-- **Fixed universal-cutoff (`U_X = V_X = max 1 ⌊X^{1/9}⌋₊`) full-mode `↔` Type-II growing-clock
equivalence across ALL `0 ≤ α ≤ 1 / 2` (including `α = 1 / 2`!) and ALL `0 ≤ θ < 7 / 9`:**
unlike `U_X = ⌊X^{(1 - 2α)/3}⌋₊` (which collapses to `1` at `α = 1 / 2`), fixed `X^{1/9}` cutoffs
decouple Type-I faster than `X^{2(1 - 2σ - 1/2)} = X^{1 - 4σ}` uniformly across `0 ≤ θ < 7 / 9`. -/
theorem fixedNinthCutoff_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII
    {σ α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (_hα0 : 0 ≤ α) (hα_le_half : α ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 7 / 9) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ↔
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  -- Prove Type-I vanishing at `α = 1 / 2` (`δ = 1 / 27 > 0`), which dominates every `α ≤ 1 / 2`.
  obtain ⟨C_hyb2, hChyb_pos, hChyb⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_em2 hσ0 hσ1
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto
      (fun X : ℕ => C_hyb2 ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ (1 / 27 : ℝ)))
      atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < (1 / 27 : ℝ) / 6)).tendsto_div_nhds_zero.comp h4).pow 6).const_mul
        ((4 : ℝ) ^ (1 / 27 : ℝ))
    rw [zero_pow (by decide : 6 ≠ 0), mul_zero] at h1
    have h2 : Tendsto
        (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ (1 / 27 : ℝ)) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ ((1 / 27 : ℝ) / 6)) 6,
        ← Real.rpow_mul (by positivity), show (1 / 27 : ℝ) / 6 * (6 : ℕ) = 1 / 27 by push_cast; ring,
        Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ (1 / 27 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos (1 / 27 : ℝ)).ne']
    simpa only [mul_zero] using h2.const_mul (C_hyb2 ^ 2)
  have hlim_32 : Tendsto (fun X : ℕ => (X : ℝ) ^ (7 / 9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim_T : Tendsto (fun X : ℕ => (X : ℝ) ^ (7 / 9 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hI_zero : Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2] with X _
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
      unfold jetClearedTypeIGrowingClockMeanSq
      exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2, hlim_32.eventually_ge_atTop 32,
          hlim_T.eventually_ge_atTop (24 * |(k₀ : ℝ)| / Real.pi)]
        with X hX2 hX32 hXT
      set U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
      set T_X : ℝ := (X : ℝ) ^ θ
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have hT_pos : 0 < T_X := Real.rpow_pos_of_pos hX_pos θ
      have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ (1 / 9 : ℝ) := by
        dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 (by norm_num)) (Nat.floor_le (by positivity))
      have hUU_pos : (0 : ℝ) < ((U_X * U_X : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
      have hUU_rpow : ((U_X * U_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 / 9 : ℝ) := by
        rw [Nat.cast_mul, show (2 / 9 : ℝ) = 1 / 9 + 1 / 9 by norm_num, Real.rpow_add hX_pos]
        exact mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
      have h32UU : 32 * U_X * U_X ≤ X := by
        have hr : ((32 * U_X * U_X : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast
          calc (32 : ℝ) * (U_X : ℝ) * (U_X : ℝ)
              = (32 : ℝ) * ((U_X * U_X : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (X : ℝ) ^ (7 / 9 : ℝ) * (X : ℝ) ^ (2 / 9 : ℝ) :=
                mul_le_mul hX32 hUU_rpow (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, show (7 / 9 : ℝ) + 2 / 9 = 1 by norm_num, Real.rpow_one]
        exact Nat.cast_le.mp hr
      have hT_band : |(k₀ : ℝ)| * T_X ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * U_X : ℕ) : ℝ)) := by
        have h1 : (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * U_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
          calc (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * U_X : ℕ) : ℝ))
              ≤ (X : ℝ) ^ (7 / 9 - θ) * ((X : ℝ) ^ θ * (X : ℝ) ^ (2 / 9 : ℝ)) :=
                mul_le_mul hXT (mul_le_mul_of_nonneg_left hUU_rpow hT_pos.le)
                  (by positivity) (by positivity)
            _ = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
                  show 7 / 9 - θ + (θ + 2 / 9) = 1 by ring, Real.rpow_one]
        have h2 := (div_le_iff₀ Real.pi_pos).mp (by
          calc (24 * |(k₀ : ℝ)| * (T_X * ((U_X * U_X : ℕ) : ℝ))) / Real.pi
              = (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * U_X : ℕ) : ℝ)) := by ring
            _ ≤ (X : ℝ) := h1)
        calc |(k₀ : ℝ)| * T_X
            ≤ ((Real.pi / 24) * (X : ℝ)) / ((U_X * U_X : ℕ) : ℝ) :=
              (le_div_iff₀ hUU_pos).mpr (by linarith)
          _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * U_X : ℕ) : ℝ)) := by ring
      let g_sq (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIMode U_X U_X
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      have hg_cont : Continuous g_sq := by
        dsimp only [g_sq]
        have hfun : ∀ t : ℝ,
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          intro t; push_cast; ring
        simp_rw [hfun]
        have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
          (continuous_const.mul continuous_id).neg
        exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
          (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
      have hpt_t : ∀ t ∈ Set.Icc (-T_X) T_X,
          g_sq t ≤ C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (26 / 27 - 4 * σ) := by
        intro t ht
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * U_X : ℕ) : ℝ)) := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hk0_pos.le).trans hT_band
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hChyb ω (le_max_left 1 _) (le_max_left 1 _) h32UU hω_hi
        have hUU_23 : (((U_X * U_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ (X : ℝ) ^ (4 / 27 : ℝ) := by
          calc (((U_X * U_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
              ≤ ((X : ℝ) ^ (2 / 9 : ℝ)) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hUU_rpow (by norm_num)
            _ = (X : ℝ) ^ (4 / 27 : ℝ) := by
                rw [← Real.rpow_mul hX_pos.le]; congr 1; norm_num
        have hb' : ‖jetClearedDyadicTypeIMode U_X U_X
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
            C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (13 / 27 - 2 * σ) := by
          refine hb.trans ?_
          calc C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                (X : ℝ) ^ (1 / 3 - 2 * σ) * (((U_X * U_X : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
              ≤ C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                  (X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ (4 / 27 : ℝ) :=
                mul_le_mul_of_nonneg_left hUU_23 (by positivity)
            _ = C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 *
                  ((X : ℝ) ^ (1 / 3 - 2 * σ) * (X : ℝ) ^ (4 / 27 : ℝ)) := by ring
            _ = C_hyb2 * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (13 / 27 - 2 * σ) := by
                rw [← Real.rpow_add hX_pos]; congr 1; congr 1; ring
        dsimp only [g_sq]; rw [hs_eq]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ _),
          ← Real.rpow_mul hX_pos.le]
        congr 1; congr 1; push_cast; ring
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
        (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const hpt_t
      rw [intervalIntegral.integral_const, smul_eq_mul, show T_X - (-T_X) = 2 * T_X by ring] at hm
      have hms_le : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X T_X ≤
          C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (26 / 27 - 4 * σ) := by
        unfold jetClearedTypeIGrowingClockMeanSq
        calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t
            ≤ (1 / (2 * T_X)) *
                ((2 * T_X) * (C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
                  (X : ℝ) ^ (26 / 27 - 4 * σ))) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (26 / 27 - 4 * σ) := by
              field_simp [hT_pos.ne']
      have hexp_le :
          (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (26 / 27 - 4 * σ) ≤
            1 / (X : ℝ) ^ (1 / 27 : ℝ) := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ (1 / 27 : ℝ)), ← Real.rpow_neg hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X T_X
          ≤ (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
              (C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (26 / 27 - 4 * σ)) :=
            mul_le_mul_of_nonneg_left hms_le (Real.rpow_nonneg hX_pos.le _)
        _ = C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (26 / 27 - 4 * σ)) := by ring
        _ ≤ C_hyb2 ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (1 / (X : ℝ) ^ (1 / 27 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = C_hyb2 ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ (1 / 27 : ℝ)) := by ring
  exact fullMode_iff_typeII_of_typeI_vanishing hσ1 (by norm_num) (by norm_num) hθ0 k₀ hI_zero

/-- Polylogarithmic growing-clock pure Type-II reading at **fixed universal `α`-independent cutoffs**
`U_X = V_X = max 1 ⌊X^{1/9}⌋₊`. -/
def FixedNinthCutoffPolylogTypeIIReading (σ A : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((Real.log (4 * (X : ℝ))) ^ A) ≤
        K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))

/-- **Fixed universal-cutoff (`U_X = V_X = max 1 ⌊X^{1/9}⌋₊`) all-strip polylogarithmic `IsRuler`
(`0 < σ < 1 / 2`, `A ≥ 0`, `k₀ ≠ 0`):**
unlike earlier Type-II rulers whose cutoffs `⌊X^{(1 - α)/3}⌋₊` depended on `α`, one fixed
universal cutoff `max 1 ⌊X^{1/9}⌋₊` forms an exact `IsRuler` for `zetaZeroWidth` across the entire
half-open critical strip `[0, 1 / 2)`. -/
theorem isRuler_fixedNinthCutoff_polylogGrowingClockL2TypeIIReading
    {σ A : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hA0 : 0 ≤ A)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (FixedNinthCutoffPolylogTypeIIReading σ A k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  constructor
  · intro hsup α hα0 hα_lt
    set δ : ℝ := ((1 / 2 - β) - α) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    set α' : ℝ := α + δ
    have hα'0 : 0 < α' := by dsimp only [α']; linarith
    have hα'_lt : α' < 1 / 2 - β := by dsimp only [α', δ]; linarith
    have hα'_half : α' < 1 / 2 := by linarith
    have huv' : (1 / 9 : ℝ) + 1 / 9 < 1 - α' := by linarith
    obtain ⟨K_I, hKI_pos, hKI⟩ :=
      unconditional_jetClearedModeTypeI_power_bound
        (u := 1 / 9) (v := 1 / 9) hσ0 hσ1 (by norm_num) (by norm_num) hα'0 hα'_half huv'
    obtain ⟨K_vm, hKvm_pos, hKvm⟩ :=
      dyadicVonMangoldtMode_bound_of_zeroReSup_lt hσ0 hσ1 hα'0 hα'_half (by linarith)
    obtain ⟨B_log, hBlog_pos, hBlog⟩ := exists_polylog_div_rpow_bound A hδ_pos
    have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (8 / 9 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ (1 / 9 : ℝ)⌋₊
      (∑ n ∈ Finset.Ico k (2 * k), |jetClearedTypeIICoeff U_k U_k n|) *
        (k : ℝ) ^ (2 * σ + α - 1)
    have hpad_nn : ∀ k : ℕ, 0 ≤ pad_II k := fun k =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    set M_amp : ℝ := (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log +
      (∑ k ∈ Finset.range X₁, pad_II k) + 1
    refine ⟨M_amp ^ 2, by
        dsimp only [M_amp]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun X hX2 => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
    set T_X : ℝ := (Real.log (4 * (X : ℝ))) ^ A
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
      have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h
    have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hlog_ge1 hA0
    have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
    have hpt_X : ∀ t ∈ Set.Icc (-T_X) T_X,
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
        M_amp * (X : ℝ) ^ (1 - 2 * σ - α) := by
      intro t ht_m
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
      by_cases hge : X₁ ≤ X
      · obtain ⟨_, hXu2⟩ := hX₁ X hge
        have hUX_lt : U_X < X := by
          have hfl_lt : (⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊ : ℝ) < (X : ℝ) := by
            have h1 : (⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 9 : ℝ) :=
              Nat.floor_le (by positivity)
            have h2 : 2 * (X : ℝ) ^ (1 / 9 : ℝ) ≤ (X : ℝ) := by
              calc 2 * (X : ℝ) ^ (1 / 9 : ℝ)
                  ≤ (X : ℝ) ^ (8 / 9 : ℝ) * (X : ℝ) ^ (1 / 9 : ℝ) :=
                    mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
                _ = (X : ℝ) := by
                    rw [← Real.rpow_add hX_pos, show (8 / 9 : ℝ) + 1 / 9 = 1 by norm_num,
                      Real.rpow_one]
            have hu_pos : 0 < (X : ℝ) ^ (1 / 9 : ℝ) := Real.rpow_pos_of_pos hX_pos _
            linarith
          exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        rw [hs_eq]
        set s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s
        have heq_II : jetClearedDyadicTypeIIMode U_X U_X s X =
            (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
              (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X) := by
          rw [hdecomp]; ring
        rw [heq_II]
        have htri := norm_sub_le
          (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X)
          (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X)
        have hb1 := hKvm ω X hX2
        have hb2 := hKI ω X hX2
        have hω_le : 1 + |ω| ≤ (1 + |(k₀ : ℝ)|) * T_X := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          have ht_abs : |t| ≤ T_X := abs_le.mpr ht_m
          have h1 : |(k₀ : ℝ)| * |t| ≤ |(k₀ : ℝ)| * T_X :=
            mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
          nlinarith [hT_ge1]
        have hTX_rpow : T_X * (X : ℝ) ^ (1 - 2 * σ - α') ≤ B_log * (X : ℝ) ^ (1 - 2 * σ - α) := by
          calc T_X * (X : ℝ) ^ (1 - 2 * σ - α')
              ≤ (B_log * (X : ℝ) ^ δ) * (X : ℝ) ^ (1 - 2 * σ - α') :=
                mul_le_mul_of_nonneg_right (hBlog X hX2) (Real.rpow_nonneg hX_pos.le _)
            _ = B_log * ((X : ℝ) ^ δ * (X : ℝ) ^ (1 - 2 * σ - α')) := by ring
            _ = B_log * (X : ℝ) ^ (1 - 2 * σ - α) := by
                rw [← Real.rpow_add hX_pos]; congr 2; dsimp only [α']; ring
        have hM_ge : (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log ≤ M_amp := by
          dsimp only [M_amp]; linarith
        calc ‖(CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
                (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X)‖
            ≤ (K_vm + K_I) * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') := by
              linarith [htri, hb1, hb2,
                show K_vm * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') +
                    K_I * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') =
                  (K_vm + K_I) * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') by ring]
          _ ≤ (K_vm + K_I) * ((1 + |(k₀ : ℝ)|) * T_X) * (X : ℝ) ^ (1 - 2 * σ - α') :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hω_le (by positivity))
                (Real.rpow_nonneg hX_pos.le _)
          _ = (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * (T_X * (X : ℝ) ^ (1 - 2 * σ - α')) := by ring
          _ ≤ (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * (B_log * (X : ℝ) ^ (1 - 2 * σ - α)) :=
              mul_le_mul_of_nonneg_left hTX_rpow (by positivity)
          _ = ((K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
          _ ≤ M_amp * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hX_pos.le _)
      · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
        have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
          Finset.single_le_sum (f := pad_II) (fun k _ => hpad_nn k) hmem
        have htriv :
            ‖jetClearedDyadicTypeIIMode U_X U_X
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
            (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X U_X n|) *
              (X : ℝ) ^ (-(2 * σ)) := by
          unfold jetClearedDyadicTypeIIMode jetClearedTypeIICoeff
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_ge : (X : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX_pos hn_ge
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            show (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)).re = -(2 * σ)
              by simp]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hX_pos hn_ge (by linarith)) (abs_nonneg _)
        have hscale_le :
            (X : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (2 * σ + α - 1) * (X : ℝ) ^ (1 - 2 * σ - α) := by
          rw [← Real.rpow_add hX_pos, show (2 * σ + α - 1) + (1 - 2 * σ - α) = 0 by ring]
          exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX1) (by linarith)
        have hM_ge : pad_II X ≤ M_amp := by
          dsimp only [M_amp]
          have : 0 ≤ (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log := by positivity
          linarith
        calc ‖jetClearedDyadicTypeIIMode U_X U_X
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖
            ≤ pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
              refine htriv.trans ?_
              have hsum_abs_nn :
                  0 ≤ ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X U_X n| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              calc (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X U_X n|) *
                      (X : ℝ) ^ (-(2 * σ))
                  ≤ (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X U_X n|) *
                      ((X : ℝ) ^ (2 * σ + α - 1) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
                    mul_le_mul_of_nonneg_left hscale_le hsum_abs_nn
                _ = pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
                    dsimp only [pad_II, U_X]; ring
          _ ≤ M_amp * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hX_pos.le _)
    let g_sq (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X U_X
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    have hg_cont : Continuous g_sq := by
      dsimp only [g_sq]
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      exact ((continuous_jetClearedMode_pieces hX1 σ
        (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
    have hpt_sq : ∀ t ∈ Set.Icc (-T_X) T_X,
        g_sq t ≤ M_amp ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := fun t ht => by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hpt_X t ht) 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
      congr 1; congr 1; push_cast; ring
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
      (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const hpt_sq
    rw [intervalIntegral.integral_const, smul_eq_mul, show T_X - (-T_X) = 2 * T_X by ring] at hm
    unfold jetClearedGrowingClockMeanSq
    calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t
        ≤ (1 / (2 * T_X)) * ((2 * T_X) * (M_amp ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = M_amp ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by field_simp [hT_pos.ne']
  · -- Reverse (`FixedNinthCutoffPolylogTypeIIReading σ A k₀ β ⇒ zeroReSup ≤ 1 / 2 + β`):
    intro hread
    by_contra hgt
    replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
    have hsup_le1 := _root_.RHTower.zeroReSup_le_one
    set δ : ℝ := (_root_.RHTower.zeroReSup - (1 / 2 + β)) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    set α : ℝ := (1 / 2 - β) - min δ ((1 / 2 - β) / 2)
    have hα0 : 0 < α := by
      have : min δ ((1 / 2 - β) / 2) ≤ (1 / 2 - β) / 2 := min_le_right _ _
      dsimp only [α]; linarith
    have hα_lt : α < 1 / 2 - β := by
      have : 0 < min δ ((1 / 2 - β) / 2) := lt_min hδ_pos (by linarith)
      dsimp only [α]; linarith
    have hα_half : α < 1 / 2 := by linarith
    obtain ⟨K, hK_pos, hK⟩ := hread α hα0 hα_lt
    -- Bound `(log(4 X))^A ≤ B_log * X^{δ_log}` with `δ_log := min α ((1 / 2 - β - α) / 2)`?
    -- Better: restrict `∫_{-T_X}^{T_X}` (`1 ≤ T_X`) to `[-1, 1]` and multiply by `2 * (log(4 X))^A ≤ 2 * B_log * X^{2 * η}`!
    set η : ℝ := min (α / 2) (min δ ((1 / 2 - β) / 2) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hα0)
      (half_pos (lt_min hδ_pos (by linarith)))
    set α_eff : ℝ := α - η
    have hα_eff0 : 0 < α_eff := by
      have : η ≤ α / 2 := min_le_left _ _
      dsimp only [α_eff]; linarith
    have hα_eff_half : α_eff < 1 / 2 := by dsimp only [α_eff]; linarith
    have huv_eff : (1 / 9 : ℝ) + 1 / 9 < 1 - α_eff := by linarith
    obtain ⟨B_log, hBlog_pos, hBlog⟩ := exists_polylog_div_rpow_bound A (by positivity : 0 < 2 * η)
    have hunit_le : _root_.RHTower.zeroReSup ≤ 1 - α_eff := by
      refine zeroReSup_le_of_unitWindow_L2_typeII
        (u := 1 / 9) (v := 1 / 9) hσ0 hσ1 hk₀ hα_eff0 hα_eff_half (by norm_num) (by norm_num)
        huv_eff (show 0 < 2 * K * B_log by positivity) fun X hX2 => ?_
      set U_X := max 1 ⌊(X : ℝ) ^ (1 / 9 : ℝ)⌋₊
      set T_X : ℝ := (Real.log (4 * (X : ℝ))) ^ A
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
        have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
        have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
        have h := Real.log_le_log (Real.exp_pos 1) hexp
        rwa [Real.log_exp] at h
      have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hlog_ge1 hA0
      have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
      let g_sq (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      have hg_cont : Continuous g_sq := by
        dsimp only [g_sq]
        have hfun : ∀ t : ℝ,
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          intro t; push_cast; ring
        simp_rw [hfun]
        exact ((continuous_jetClearedMode_pieces hX1 σ
          (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
      have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-T_X) (-1)) (hg_cont.intervalIntegrable (-1) 1)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-T_X) 1) (hg_cont.intervalIntegrable 1 T_X)
      have hnn_l : 0 ≤ ∫ t in (-T_X)..(-1), g_sq t :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have hnn_r : 0 ≤ ∫ t in (1 : ℝ)..T_X, g_sq t :=
        intervalIntegral.integral_nonneg hT_ge1 fun _ _ => sq_nonneg _
      have hsub_int : (∫ t in (-1 : ℝ)..1, g_sq t) ≤ ∫ t in (-T_X)..T_X, g_sq t := by linarith
      have hg_X := hK X hX2
      unfold jetClearedGrowingClockMeanSq at hg_X
      have hfull_le : (∫ t in (-T_X)..T_X, g_sq t) ≤
          (2 * T_X) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
        have hm := mul_le_mul_of_nonneg_left hg_X (by positivity : 0 ≤ 2 * T_X)
        have hcancel : (2 * T_X) * ((1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t) =
            ∫ t in (-T_X)..T_X, g_sq t := by field_simp [hT_pos.ne']
        rwa [hcancel] at hm
      calc (∫ t in (-1 : ℝ)..1, g_sq t)
          ≤ (2 * T_X) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := hsub_int.trans hfull_le
        _ ≤ (2 * (B_log * (X : ℝ) ^ (2 * η))) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hBlog X hX2) zero_le_two) (by positivity)
        _ = (2 * K * B_log) * ((X : ℝ) ^ (2 * η) * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by ring
        _ = (2 * K * B_log) * (X : ℝ) ^ (2 * (1 - 2 * σ - α_eff)) := by
            rw [← Real.rpow_add hX_pos]; congr 2; dsimp only [α_eff]; ring
    have hη_le : η ≤ min δ ((1 / 2 - β) / 2) / 2 := min_le_right _ _
    have hmin_le : min δ ((1 / 2 - β) / 2) ≤ δ := min_le_left _ _
    have h1_sub : 1 - α_eff < _root_.RHTower.zeroReSup := by
      dsimp only [α_eff, α, δ] at hη_le hmin_le ⊢
      linarith
    linarith

/-- **Fixed universal-cutoff (`U_X = V_X = max 1 ⌊X^{1/9}⌋₊`) all-strip polylogarithmic
`RiemannHypothesis` equivalence (`0 < σ < 1 / 2`, `A ≥ 0`, `k₀ ≠ 0`):**
`RiemannHypothesis` is unconditionally equivalent to sub-critical `L²([-(\log(4 X))^A, (\log(4 X))^A])`
decay of `jetClearedDyadicTypeIIMode` at the single fixed universal cutoff `max 1 ⌊X^{1/9}⌋₊`. -/
theorem rh_iff_fixedNinthCutoff_polylogGrowingClockL2TypeII
    {σ A : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hA0 : 0 ≤ A)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔ FixedNinthCutoffPolylogTypeIIReading σ A k₀ 0 := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
  have hr := isRuler_fixedNinthCutoff_polylogGrowingClockL2TypeIIReading hσ0 hσ1 hA0 hk₀
    0 ⟨le_rfl, by norm_num⟩
  constructor
  · intro h0
    exact hr.mp (le_of_eq h0)
  · intro hread
    exact le_antisymm (hr.mpr hread) GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg

#print axioms norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_em2
#print axioms norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_em2
#print axioms zetaFree_uniform_overHeight_typeI_tendsto_zero_em2
#print axioms zetaFree_uniform_overHeight_typeI_superSqrt_fixedNinthCutoff
#print axioms integral_normSq_jetClearedDyadicTypeIMode_le_allHeight
#print axioms zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_em2
#print axioms fullDyadicVonMangoldt_allBandwidth_growingClockMeanSq_iff_typeII
#print axioms fixedNinthCutoff_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII
#print axioms isRuler_fixedNinthCutoff_polylogGrowingClockL2TypeIIReading
#print axioms rh_iff_fixedNinthCutoff_polylogGrowingClockL2TypeII

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
