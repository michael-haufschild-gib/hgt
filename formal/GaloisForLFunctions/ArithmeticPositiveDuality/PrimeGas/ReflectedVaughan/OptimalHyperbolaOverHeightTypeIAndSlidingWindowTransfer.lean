import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.SecondOrderEulerMaclaurinAndAllBandwidthTypeIITransfer
import GaloisForLFunctions.RHTower.DQPTEulerMaclaurin

/-!
# Fiber-Adaptive Coupled-Order Euler–Maclaurin Type-I Decoupling, Saturation of the Optimal `u + v < 1 - α` Over-Height Hyperbola Cone, and Undiluted Sliding-Window Type-II Transfer

This module eliminates the fractional crossover exponent penalty `X^{1/(K+1)} (U V)^{K/(K+1)}`
between Euler–Maclaurin summation and over-height Kuzmin–Landau cancellation on divisor fibers of
`jetClearedDyadicTypeIMode`, saturates the full optimal Dirichlet-hyperbola cutoff cone
`u + v < 1 - α` across over-height frequency trajectories, and removes the `θ / 2` growing-clock
dilution loss via sliding unit windows:

1. **Unified recursive log-power derivative tower and fiber-adaptive coupled-order Euler–Maclaurin
   Type-I decoupling (`norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_coupledEM`)**:
   - Because `jetClearedDyadicTypeIMode U V s X - dyadicSmoothMode s X` is independent of the
     Euler–Maclaurin expansion order, choosing on each divisor fiber `1 ≤ b ≤ 32 U V`
     (`256 U V ≤ X`, `L_b = X / b ≥ 8`) the adaptive order `m_b = ⌊L_b / 4⌋₊ - 1` inside
     `RHTower.DQPT.dqpt_euler_maclaurin` bounds every rising factor `‖s + i‖ ≤ L_b` across
     `|ω| ≤ (1 / 64) · X / (U V)` while geometric even-Bernoulli decay `|B_{2 m_b + 2}| / (2 m_b + 2)! ≤ 4 / (2π)^{2 m_b + 2}`
     absorbs the fiber length `N_b ≤ 2 L_b`, proving
     `‖jetClearedDyadicTypeIMode U V (2σ + iω) X - dyadicSmoothMode (2σ + iω) X‖ ≤ C_{EM,∞} log(4 X) U V X^{-2σ}`.

2. **Sharp height-uniform over-height Type-I bound and saturation of `u + v < 1 - α`
   (`norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal`,
   `zetaFree_uniform_overHeight_typeI_tendsto_zero_optimal`,
   `zetaFree_uniform_overHeight_typeI_superSqrt_optimalTriangle`)**:
   - Matching coupled-order Euler–Maclaurin (`|ω| ≤ (1 / 64) · X / (U V)`) with over-height
     Kuzmin–Landau (`(1 / 64) · X / (U V) < |ω| ≤ (π / 24) · X / (U V)`) yields
     `‖jetClearedDyadicTypeIMode U V (2σ + iω) X - dyadicSmoothMode (2σ + iω) X‖ ≤ C_opt (log(4 X))³ U V X^{-2σ}`
     uniformly across the entire Kuzmin–Landau horizon (including `ω = 0`), saturating the full
     optimal Dirichlet-hyperbola cone `u + v < 1 - α` across all `0 ≤ α < 1` and unlocking the
     entire critical-line triangle `u + v < 1 / 2` (e.g. `u = v = 1 / 5`) at `α = 1 / 2`.

3. **Optimal-cone growing-clock vanishing and undiluted sliding unit-window over-height equivalence
   (`zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_optimal`,
   `zetaFree_slidingUnitWindow_typeI_tendsto_zero_optimal`,
   `slidingUnitWindow_fullDyadicVonMangoldt_iff_typeII_optimal`,
   `zeroReSup_le_of_slidingUnitWindow_full_or_typeII`)**:
   - Extends growing-clock Type-I vanishing across the optimal cone `u + v < 1 - α` and establishes
     uniform sliding unit-window `[τ - 1, τ + 1]` full-mode `↔` Type-II equivalence across
     `|τ| ≤ X^θ` (`0 ≤ θ < 1 - (u + v)`), forcing `zeroReSup ≤ 1 - α` with **zero** `θ / 2`
     dilution loss from either pure Type-II or the sieve-free full dyadic von Mangoldt mode.

4. **Full critical-line triangle `u + v < 1 / 2` universal-cutoff equivalence and all-strip `IsRuler`
   (`optimalTriangle_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII`,
   `isRuler_optimalTriangle_polylogGrowingClockL2TypeIIReading`,
   `rh_iff_optimalTriangle_polylogGrowingClockL2TypeII`)**:
   - Upgrades fixed universal-cutoff growing-clock full-mode `↔` Type-II equivalence (`0 ≤ α ≤ 1 / 2`,
     `0 ≤ θ < 1 - (u + v)`) and all-strip polylogarithmic `IsRuler` / `RiemannHypothesis`
     characterization from `u = v = 1 / 9` (`u + v < 1 / 4`) to **every** fixed pair `u > 0, v > 0`
     in the optimal critical-line triangle `u + v < 1 / 2`.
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

/-! ### Part 1: Unified Log-Power Derivative Tower and Coupled-Order Euler–Maclaurin on Divisor Fibers -/

private lemma ofReal_mul_cpow_opt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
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

private lemma ofReal_div_cpow_opt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← ofReal_mul_cpow_opt hq hy z, div_mul_cancel₀ x hy.ne']

private lemma two_cpow_one_sub_sub_one_ne_zero_opt {s : ℂ} (hs : s.re < 1) :
    (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := by
  intro h
  have heq : (2 : ℂ) ^ (1 - s) = 1 := sub_eq_zero.mp h
  have hn := congrArg norm heq
  rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re] at hn
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow one_lt_two (by linarith only [hs])
  linarith only [hn, hgt]

private lemma fibreStart_bounds_opt {Y k : ℕ} (hk : 1 ≤ k) (hkY : k ≤ Y) :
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

private lemma hasDerivAt_ofReal_cpow_const_pos_opt {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const hmem
  have hcomp := hout.comp x hb
  have hfun : (fun y : ℝ => (y : ℂ) ^ c) = (fun z : ℂ => z ^ c) ∘ Complex.ofReal := rfl
  rw [hfun]
  exact hcomp.congr_deriv (by ring)

private lemma continuousOn_ofReal_cpow_Ici_pos_opt (c : ℂ) {A : ℝ} (hA : 0 < A) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Set.Ici A) := by
  refine ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy => Or.inl ?_
  simpa using lt_of_lt_of_le hA hy

private lemma continuousOn_ofReal_log_Ici_pos_opt {A : ℝ} (hA : 0 < A) :
    ContinuousOn (fun y : ℝ => (Real.log y : ℂ)) (Set.Ici A) :=
  Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun _ hy => (lt_of_lt_of_le hA hy).ne')

private lemma norm_le_abs_re_add_abs_im_opt (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hz : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  have ht := norm_add_le ((z.re : ℝ) : ℂ) (((z.im : ℝ) : ℂ) * Complex.I)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at ht
  exact ht

private lemma re_finset_sum_opt {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma im_finset_sum_opt {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma abs_bernoulli_even_div_factorial_le_opt (m : ℕ) :
    |((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) ≤
      4 / (2 * Real.pi) ^ (2 * m + 2) := by
  have hk : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
  have hb := (_root_.RHTower.DQPT.dqpt_abs_bernoulli_bounds hk).2
  have h4 := _root_.RHTower.DQPT.dqpt_four_le_two_pow hk
  rw [h2m] at hb h4
  have hfac : (0 : ℝ) < ((2 * m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 2) := by positivity
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 / (2 : ℝ) ^ (2 * m + 2) := by
    have hdiv : 2 / (2 : ℝ) ^ (2 * m + 2) ≤ 1 / 2 :=
      (div_le_div_iff₀ h2pow_pos (by norm_num)).mpr (by linarith)
    linarith
  have hinv : ((1 : ℝ) - 2 / (2 : ℝ) ^ (2 * m + 2))⁻¹ ≤ 2 := by
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    norm_num at hi
    exact hi
  rw [div_le_iff₀ hfac]
  refine hb.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hinv
    (by positivity : 0 ≤ 2 * ((2 * m + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * m + 2))
  linarith [show 2 * ((2 * m + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * m + 2) * 2 =
      4 / (2 * Real.pi) ^ (2 * m + 2) * ((2 * m + 2).factorial : ℝ) by ring]

private lemma sum_bernoulli_even_div_factorial_le_eighth (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1),
      |((bernoulli (2 * r + 2) : ℚ) : ℝ)| / (((2 * r + 2).factorial : ℕ) : ℝ)) ≤ 1 / 8 := by
  have hgeom : ∀ k : ℕ,
      35 * (∑ r ∈ Finset.range (k + 1), ((1 / 36 : ℝ) ^ (r + 1))) =
        1 - (1 / 36 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ (n := k + 1), mul_add, ih]
      simp only [pow_succ]
      ring
  have hpi6 : (6 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
  have hterm : ∀ r ∈ Finset.range (m + 1),
      |((bernoulli (2 * r + 2) : ℚ) : ℝ)| / (((2 * r + 2).factorial : ℕ) : ℝ) ≤
        4 * ((1 / 36 : ℝ) ^ (r + 1)) := by
    intro r _
    refine (abs_bernoulli_even_div_factorial_le_opt r).trans ?_
    have hpow : (36 : ℝ) ^ (r + 1) ≤ (2 * Real.pi) ^ (2 * r + 2) := by
      calc (36 : ℝ) ^ (r + 1) = ((6 : ℝ) ^ 2) ^ (r + 1) := by norm_num
        _ = (6 : ℝ) ^ (2 * r + 2) := by rw [← pow_mul, show 2 * (r + 1) = 2 * r + 2 by omega]
        _ ≤ (2 * Real.pi) ^ (2 * r + 2) := pow_le_pow_left₀ (by norm_num) hpi6 _
    have hdiv : 4 / (2 * Real.pi) ^ (2 * r + 2) ≤ 4 / (36 : ℝ) ^ (r + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    refine hdiv.trans_eq ?_
    rw [one_div_pow]; ring
  calc (∑ r ∈ Finset.range (m + 1),
          |((bernoulli (2 * r + 2) : ℚ) : ℝ)| / (((2 * r + 2).factorial : ℕ) : ℝ))
      ≤ ∑ r ∈ Finset.range (m + 1), (4 * ((1 / 36 : ℝ) ^ (r + 1))) := Finset.sum_le_sum hterm
    _ = 4 * (∑ r ∈ Finset.range (m + 1), ((1 / 36 : ℝ) ^ (r + 1))) := (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / 8 := by
        have hpos : (0 : ℝ) ≤ (1 / 36 : ℝ) ^ (m + 1) := by positivity
        linarith [hgeom m]

private lemma eight_mul_le_four_pow : ∀ {k : ℕ}, 2 ≤ k → 8 * k ≤ 4 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.pow_succ]
    nlinarith

private lemma sum_Ico_eq_sum_range_sub_last {M₁ M₂ : ℕ} (h12 : M₁ ≤ M₂) (g : ℝ → ℝ) :
    (∑ k ∈ Finset.Ico M₁ M₂, g (k : ℝ)) =
      (∑ n ∈ Finset.range (M₂ - M₁ + 1), g ((M₁ : ℝ) + (n : ℝ))) -
        g ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h12
  rw [Nat.add_sub_cancel_left]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show M₁ + (N + 1) = (M₁ + N) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : M₁ ≤ M₁ + N),
      Finset.sum_range_succ (n := N + 1), ih (Nat.le_add_right M₁ N)]
    push_cast; ring

private lemma abs_real_euler_maclaurin_Ico_le
    {M₁ M₂ m : ℕ} (h12 : M₁ ≤ M₂)
    {G : ℕ → ℝ → ℝ}
    (hG : _root_.RHTower.DQPT.DqptDerivTower G (Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ))))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hG_bd : ∀ j : ℕ, j ≤ 2 * m + 2 →
      ∀ x ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ)), |G j x| ≤ B)
    (hrem_scale : ((M₂ - M₁ : ℕ) : ℝ) ≤ (2 * Real.pi) ^ (2 * m + 2)) :
    |(∑ k ∈ Finset.Ico M₁ M₂, G 0 (k : ℝ)) - ∫ x in (M₁ : ℝ)..(M₂ : ℝ), G 0 x| ≤ 6 * B := by
  set N : ℕ := M₂ - M₁
  have hM2_eq : (M₁ : ℝ) + (N : ℝ) = (M₂ : ℝ) := by
    dsimp only [N]; rw [Nat.cast_sub h12]; ring
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have ha_mem : (M₁ : ℝ) ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + (N : ℝ)) := ⟨le_rfl, by linarith⟩
  have hb_mem : (M₁ : ℝ) + (N : ℝ) ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + (N : ℝ)) := ⟨by linarith, le_rfl⟩
  have hem := _root_.RHTower.DQPT.dqpt_euler_maclaurin m N hG
  have hico := sum_Ico_eq_sum_range_sub_last h12 (G 0)
  change (∑ k ∈ Finset.Ico M₁ M₂, G 0 (k : ℝ)) =
    (∑ n ∈ Finset.range (N + 1), G 0 ((M₁ : ℝ) + (n : ℝ))) - G 0 ((M₁ : ℝ) + (N : ℝ)) at hico
  have hdiff_eq :
      (∑ k ∈ Finset.Ico M₁ M₂, G 0 (k : ℝ)) - (∫ x in (M₁ : ℝ)..(M₂ : ℝ), G 0 x) =
        (G 0 (M₁ : ℝ) - G 0 ((M₁ : ℝ) + (N : ℝ))) / 2 +
          (∑ r ∈ Finset.range (m + 1),
            ((bernoulli (2 * r + 2) : ℚ) : ℝ) / (((2 * r + 2).factorial : ℕ) : ℝ) *
              (G (2 * r + 1) ((M₁ : ℝ) + (N : ℝ)) - G (2 * r + 1) (M₁ : ℝ))) -
          (∑ n ∈ Finset.range N,
            _root_.RHTower.DQPT.dqptEMJ G (2 * m + 2) ((M₁ : ℝ) + (n : ℝ))) := by
    rw [← hM2_eq, hico, hem]
    ring
  rw [hdiff_eq]
  -- 1. Trapezoidal jump:
  have htrap : |(G 0 (M₁ : ℝ) - G 0 ((M₁ : ℝ) + (N : ℝ))) / 2| ≤ B := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h0a := hG_bd 0 (by omega) _ ha_mem
    have h0b := hG_bd 0 (by omega) _ hb_mem
    have htri := abs_sub (G 0 (M₁ : ℝ)) (G 0 ((M₁ : ℝ) + (N : ℝ)))
    linarith
  -- 2. Odd-derivative Bernoulli boundary sum:
  have hbern_sum :
      |∑ r ∈ Finset.range (m + 1),
          ((bernoulli (2 * r + 2) : ℚ) : ℝ) / (((2 * r + 2).factorial : ℕ) : ℝ) *
            (G (2 * r + 1) ((M₁ : ℝ) + (N : ℝ)) - G (2 * r + 1) (M₁ : ℝ))| ≤
        (1 / 4 : ℝ) * B := by
    calc |∑ r ∈ Finset.range (m + 1),
            ((bernoulli (2 * r + 2) : ℚ) : ℝ) / (((2 * r + 2).factorial : ℕ) : ℝ) *
              (G (2 * r + 1) ((M₁ : ℝ) + (N : ℝ)) - G (2 * r + 1) (M₁ : ℝ))|
        ≤ ∑ r ∈ Finset.range (m + 1),
            (|((bernoulli (2 * r + 2) : ℚ) : ℝ)| / (((2 * r + 2).factorial : ℕ) : ℝ)) *
              (2 * B) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr_lt : r < m + 1 := Finset.mem_range.mp hr
          have hfac_pos : (0 : ℝ) < (((2 * r + 2).factorial : ℕ) : ℝ) := by
            exact_mod_cast Nat.factorial_pos _
          rw [abs_mul, abs_div, abs_of_pos hfac_pos]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := hG_bd (2 * r + 1) (by omega) _ hb_mem
          have h2 := hG_bd (2 * r + 1) (by omega) _ ha_mem
          have htri := abs_sub (G (2 * r + 1) ((M₁ : ℝ) + (N : ℝ))) (G (2 * r + 1) (M₁ : ℝ))
          linarith
      _ = (∑ r ∈ Finset.range (m + 1),
            |((bernoulli (2 * r + 2) : ℚ) : ℝ)| / (((2 * r + 2).factorial : ℕ) : ℝ)) * (2 * B) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 8 : ℝ) * (2 * B) :=
          mul_le_mul_of_nonneg_right (sum_bernoulli_even_div_factorial_le_eighth m) (by positivity)
      _ = (1 / 4 : ℝ) * B := by ring
  -- 3. Cell-integral remainder at order `2 m + 2`:
  have hcell_bd : ∀ n ∈ Finset.range N,
      |_root_.RHTower.DQPT.dqptEMJ G (2 * m + 2) ((M₁ : ℝ) + (n : ℝ))| ≤
        (4 / (2 * Real.pi) ^ (2 * m + 2)) * B := by
    intro n hn
    have hn_lt : n < N := Finset.mem_range.mp hn
    have hn1_le : ((n : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn_lt)
    set t : ℝ := (M₁ : ℝ) + (n : ℝ)
    unfold _root_.RHTower.DQPT.dqptEMJ
    have hpt : ∀ x ∈ Set.uIoc t (t + 1),
        ‖bernoulliFun (2 * m + 2) (x - t) / (((2 * m + 2).factorial : ℕ) : ℝ) *
          G (2 * m + 2) x‖ ≤ (4 / (2 * Real.pi) ^ (2 * m + 2)) * B := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith : t ≤ t + 1)] at hx
      have hxt_mem : x - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx_mem : x ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + (N : ℝ)) := by
        dsimp only [t] at hx
        exact ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n], by linarith [hx.2, hn1_le]⟩
      have hbf : |bernoulliFun (2 * m + 2) (x - t)| ≤
          |((bernoulli (2 * m + 2) : ℚ) : ℝ)| := by
        have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [h2]
        exact _root_.RHTower.DQPT.dqpt_abs_bernoulliFun_le (Nat.succ_ne_zero m) hxt_mem
      have hfac_pos : (0 : ℝ) < (((2 * m + 2).factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hfac_pos]
      exact mul_le_mul
        (((div_le_div_of_nonneg_right hbf hfac_pos.le).trans
          (abs_bernoulli_even_div_factorial_le_opt m)))
        (hG_bd (2 * m + 2) le_rfl x hx_mem)
        (abs_nonneg _) (by positivity)
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, show t + 1 - t = 1 by ring, abs_one, mul_one] at hm
    exact hm
  have hrem_sum :
      |∑ n ∈ Finset.range N,
          _root_.RHTower.DQPT.dqptEMJ G (2 * m + 2) ((M₁ : ℝ) + (n : ℝ))| ≤ 4 * B := by
    have hden_pos : (0 : ℝ) < (2 * Real.pi) ^ (2 * m + 2) := by positivity
    calc |∑ n ∈ Finset.range N,
            _root_.RHTower.DQPT.dqptEMJ G (2 * m + 2) ((M₁ : ℝ) + (n : ℝ))|
        ≤ ∑ _n ∈ Finset.range N, ((4 / (2 * Real.pi) ^ (2 * m + 2)) * B) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell_bd)
      _ = (N : ℝ) * ((4 / (2 * Real.pi) ^ (2 * m + 2)) * B) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 4 * ((N : ℝ) / (2 * Real.pi) ^ (2 * m + 2)) * B := by ring
      _ ≤ 4 * 1 * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hrem_scale) (by norm_num))
            hB0
      _ = 4 * B := by ring
  have htri1 := abs_sub
    ((G 0 (M₁ : ℝ) - G 0 ((M₁ : ℝ) + (N : ℝ))) / 2 +
      ∑ r ∈ Finset.range (m + 1),
        ((bernoulli (2 * r + 2) : ℚ) : ℝ) / (((2 * r + 2).factorial : ℕ) : ℝ) *
          (G (2 * r + 1) ((M₁ : ℝ) + (N : ℝ)) - G (2 * r + 1) (M₁ : ℝ)))
    (∑ n ∈ Finset.range N,
      _root_.RHTower.DQPT.dqptEMJ G (2 * m + 2) ((M₁ : ℝ) + (n : ℝ)))
  have htri2 := abs_add_le
    ((G 0 (M₁ : ℝ) - G 0 ((M₁ : ℝ) + (N : ℝ))) / 2)
    (∑ r ∈ Finset.range (m + 1),
      ((bernoulli (2 * r + 2) : ℚ) : ℝ) / (((2 * r + 2).factorial : ℕ) : ℝ) *
        (G (2 * r + 1) ((M₁ : ℝ) + (N : ℝ)) - G (2 * r + 1) (M₁ : ℝ)))
  linarith

private lemma norm_complex_euler_maclaurin_Ico_le
    {M₁ M₂ m : ℕ} (h12 : M₁ ≤ M₂)
    {F : ℕ → ℝ → ℂ}
    (hF : ∀ j : ℕ, ∀ x ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ)),
      HasDerivAt (F j) (F (j + 1) x) x)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hF_bd : ∀ j : ℕ, j ≤ 2 * m + 2 →
      ∀ x ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ)), ‖F j x‖ ≤ B)
    (hrem_scale : ((M₂ - M₁ : ℕ) : ℝ) ≤ (2 * Real.pi) ^ (2 * m + 2)) :
    ‖(∑ k ∈ Finset.Ico M₁ M₂, F 0 (k : ℝ)) - ∫ x in (M₁ : ℝ)..(M₂ : ℝ), F 0 x‖ ≤ 12 * B := by
  have hM2_eq : (M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ) = (M₂ : ℝ) := by
    rw [Nat.cast_sub h12]; ring
  have hF0_cont : ContinuousOn (F 0) (Set.Icc (M₁ : ℝ) (M₂ : ℝ)) := by
    rw [← hM2_eq]
    exact fun x hx => (hF 0 x hx).continuousAt.continuousWithinAt
  have hF0_int : IntervalIntegrable (F 0) volume (M₁ : ℝ) (M₂ : ℝ) :=
    hF0_cont.intervalIntegrable_of_Icc (by exact_mod_cast h12)
  let G_re : ℕ → ℝ → ℝ := fun j x => (F j x).re
  let G_im : ℕ → ℝ → ℝ := fun j x => (F j x).im
  have hGre_tower :
      _root_.RHTower.DQPT.DqptDerivTower G_re
        (Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ))) := fun j x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hF j x hx)
  have hGim_tower :
      _root_.RHTower.DQPT.DqptDerivTower G_im
        (Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ))) := fun j x hx =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hF j x hx)
  have hre_bd := abs_real_euler_maclaurin_Ico_le h12 hGre_tower hB0
    (fun j hj x hx => (Complex.abs_re_le_norm (F j x)).trans (hF_bd j hj x hx)) hrem_scale
  have him_bd := abs_real_euler_maclaurin_Ico_le h12 hGim_tower hB0
    (fun j hj x hx => (Complex.abs_im_le_norm (F j x)).trans (hF_bd j hj x hx)) hrem_scale
  have hre_eq :
      ((∑ k ∈ Finset.Ico M₁ M₂, F 0 (k : ℝ)) - ∫ x in (M₁ : ℝ)..(M₂ : ℝ), F 0 x).re =
        (∑ k ∈ Finset.Ico M₁ M₂, G_re 0 (k : ℝ)) - ∫ x in (M₁ : ℝ)..(M₂ : ℝ), G_re 0 x := by
    rw [Complex.sub_re, re_finset_sum_opt]
    have hcomm := (Complex.reCLM.intervalIntegral_comp_comm hF0_int).symm
    simpa [G_re] using congrArg (fun v => (∑ k ∈ Finset.Ico M₁ M₂, (F 0 (k : ℝ)).re) - v) hcomm
  have him_eq :
      ((∑ k ∈ Finset.Ico M₁ M₂, F 0 (k : ℝ)) - ∫ x in (M₁ : ℝ)..(M₂ : ℝ), F 0 x).im =
        (∑ k ∈ Finset.Ico M₁ M₂, G_im 0 (k : ℝ)) - ∫ x in (M₁ : ℝ)..(M₂ : ℝ), G_im 0 x := by
    rw [Complex.sub_im, im_finset_sum_opt]
    have hcomm := (Complex.imCLM.intervalIntegral_comp_comm hF0_int).symm
    simpa [G_im] using congrArg (fun v => (∑ k ∈ Finset.Ico M₁ M₂, (F 0 (k : ℝ)).im) - v) hcomm
  refine (norm_le_abs_re_add_abs_im_opt _).trans ?_
  rw [hre_eq, him_eq]
  linarith

/-- Recursive coefficient pair `(a_j, b_j)` such that the `j`-th derivative of
`(a₀ log x + b₀) x^{-s}` on `(0, ∞)` is `(a_j log x + b_j) x^{-s - j}`. -/
private def logPowerCoeff (s a₀ b₀ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (a₀, b₀)
  | j + 1 =>
    let p := logPowerCoeff s a₀ b₀ j
    (-(s + (j : ℂ)) * p.1, p.1 - (s + (j : ℂ)) * p.2)

/-- Unified derivative tower `(a_j log x + b_j) x^{-s - j}` covering both `x^{-s}` (`a₀ = 0, b₀ = 1`)
and `(log x) x^{-s}` (`a₀ = 1, b₀ = 0`). -/
private def logPowerTower (s a₀ b₀ : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  let p := logPowerCoeff s a₀ b₀ j
  (p.1 * (Real.log x : ℂ) + p.2) * (x : ℂ) ^ (-s - (j : ℂ))

private lemma hasDerivAt_logPowerTower {s a₀ b₀ : ℂ} (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logPowerTower s a₀ b₀ j) (logPowerTower s a₀ b₀ (j + 1) x) x := by
  have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  set p := logPowerCoeff s a₀ b₀ j
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hlin : HasDerivAt (fun y : ℝ => p.1 * (Real.log y : ℂ) + p.2)
      (p.1 * ((x⁻¹ : ℝ) : ℂ) + 0) x :=
    (hlog.const_mul p.1).add (hasDerivAt_const x p.2)
  have hpow := hasDerivAt_ofReal_cpow_const_pos_opt (c := -s - (j : ℂ)) hx
  unfold logPowerTower
  refine (hlin.mul hpow).congr_deriv ?_
  have hcp : (x : ℂ) ^ (-s - (j : ℂ)) =
      (x : ℂ) ^ (-s - ((j + 1 : ℕ) : ℂ)) * (x : ℂ) := by
    conv_lhs => rw [show (-s - (j : ℂ) : ℂ) = (-s - ((j + 1 : ℕ) : ℂ)) + 1 by push_cast; ring]
    rw [Complex.cpow_add _ _ hxc_ne, Complex.cpow_one]
  have hsub : -s - (j : ℂ) - 1 = -s - ((j + 1 : ℕ) : ℂ) := by push_cast; ring
  show (p.1 * ((x⁻¹ : ℝ) : ℂ) + 0) * (x : ℂ) ^ (-s - (j : ℂ)) +
      (p.1 * (Real.log x : ℂ) + p.2) * ((-s - (j : ℂ)) * (x : ℂ) ^ (-s - (j : ℂ) - 1)) =
    (-(s + (j : ℂ)) * p.1 * (Real.log x : ℂ) + (p.1 - (s + (j : ℂ)) * p.2)) *
      (x : ℂ) ^ (-s - ((j + 1 : ℕ) : ℂ))
  rw [hsub, hcp, Complex.ofReal_inv]
  field_simp [hxc_ne]; ring

private lemma norm_logPowerCoeff_plain {s : ℂ} {K : ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (hsL : ∀ i : ℕ, i < K → ‖s + (i : ℂ)‖ ≤ L) :
    ∀ j : ℕ, j ≤ K →
      (logPowerCoeff s 0 1 j).1 = 0 ∧ ‖(logPowerCoeff s 0 1 j).2‖ ≤ L ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [logPowerCoeff]
  | succ j ih =>
    intro hjK
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hsj : ‖s + (j : ℂ)‖ ≤ L := hsL j (by omega)
    dsimp only [logPowerCoeff]
    rw [h1, mul_zero, zero_sub, norm_neg, norm_mul, pow_succ']
    exact ⟨rfl, mul_le_mul hsj h2 (norm_nonneg _) hL0⟩

private lemma norm_logPowerCoeff_log {s : ℂ} {K : ℕ} {L : ℝ} (hL_pos : 0 < L)
    (hKL : (K : ℝ) ≤ L)
    (hsL : ∀ i : ℕ, i < K → ‖s + (i : ℂ)‖ ≤ L) :
    ∀ j : ℕ, j ≤ K →
      ‖(logPowerCoeff s 1 0 j).1‖ ≤ L ^ j ∧ ‖(logPowerCoeff s 1 0 j).2‖ ≤ L ^ j := by
  have haux : ∀ j : ℕ, j ≤ K →
      ‖(logPowerCoeff s 1 0 j).1‖ ≤ L ^ j ∧
        ‖(logPowerCoeff s 1 0 j).2‖ * L ≤ (j : ℝ) * L ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [logPowerCoeff]
    | succ j ih =>
      intro hjK
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hsj : ‖s + (j : ℂ)‖ ≤ L := hsL j (by omega)
      dsimp only [logPowerCoeff]
      refine ⟨?_, ?_⟩
      · rw [norm_mul, norm_neg, pow_succ']
        exact mul_le_mul hsj h1 (norm_nonneg _) hL_pos.le
      · have hmul_b : ‖(s + (j : ℂ)) * (logPowerCoeff s 1 0 j).2‖ ≤
            L * ‖(logPowerCoeff s 1 0 j).2‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hsj (norm_nonneg _)
        have htri : ‖(logPowerCoeff s 1 0 j).1 - (s + (j : ℂ)) * (logPowerCoeff s 1 0 j).2‖ ≤
            L ^ j + L * ‖(logPowerCoeff s 1 0 j).2‖ :=
          (norm_sub_le _ _).trans (add_le_add h1 hmul_b)
        calc ‖(logPowerCoeff s 1 0 j).1 - (s + (j : ℂ)) * (logPowerCoeff s 1 0 j).2‖ * L
            ≤ (L ^ j + L * ‖(logPowerCoeff s 1 0 j).2‖) * L :=
              mul_le_mul_of_nonneg_right htri hL_pos.le
          _ = L ^ (j + 1) + L * (‖(logPowerCoeff s 1 0 j).2‖ * L) := by rw [pow_succ]; ring
          _ ≤ L ^ (j + 1) + L * ((j : ℝ) * L ^ j) := by
              linarith [mul_le_mul_of_nonneg_left h2 hL_pos.le]
          _ = ((j + 1 : ℕ) : ℝ) * L ^ (j + 1) := by push_cast; rw [pow_succ]; ring
  intro j hjK
  obtain ⟨h1, h2⟩ := haux j hjK
  have hjL : (j : ℝ) ≤ L := (by exact_mod_cast hjK : (j : ℝ) ≤ (K : ℝ)).trans hKL
  refine ⟨h1, le_of_mul_le_mul_right ?_ hL_pos⟩
  calc ‖(logPowerCoeff s 1 0 j).2‖ * L
      ≤ (j : ℝ) * L ^ j := h2
    _ ≤ L * L ^ j := mul_le_mul_of_nonneg_right hjL (pow_nonneg hL_pos.le j)
    _ = L ^ j * L := mul_comm _ _

/-- Coupled-order Euler–Maclaurin approximation on a plain divisor fiber `m^{-s}` (`1 ≤ b ≤ X`,
`8 ≤ X / b`, `|ω| ≤ (X / b) / 2`). -/
private lemma fiber_cpow_sum_approx_coupledEM
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X b : ℕ} (hb1 : 1 ≤ b) (hbX : b ≤ X)
    (hLb8 : (8 : ℝ) ≤ (X : ℝ) / (b : ℝ))
    (hω_Lb : |ω| ≤ ((X : ℝ) / (b : ℝ)) / 2) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / b + 1
    let M₂ := (2 * X - 1) / b + 1
    ‖(b : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)‖ ≤
      14 * (X : ℝ) ^ (-(2 * σ)) := by
  intro s M₁ M₂
  set L : ℝ := (X : ℝ) / (b : ℝ)
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have hX1 : 1 ≤ X := le_trans hb1 hbX
  have hb2X : b ≤ 2 * X := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  obtain ⟨hM1_ge1, hM1_lo, _⟩ := fibreStart_bounds_opt hb1 hbX
  obtain ⟨_, hM2_lo, hM2_hi⟩ := fibreStart_bounds_opt hb1 hb2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_ge1
  -- Adaptive Euler–Maclaurin order `m_b := ⌊L / 4⌋₊ - 1 ≥ 1`:
  set m_b : ℕ := ⌊L / 4⌋₊ - 1
  have hfl_ge2 : 2 ≤ ⌊L / 4⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hK_eq : 2 * m_b + 2 = 2 * ⌊L / 4⌋₊ := by dsimp only [m_b]; omega
  have hK_ge2 : 2 ≤ 2 * m_b + 2 := by omega
  have hfl_le : (⌊L / 4⌋₊ : ℝ) ≤ L / 4 := Nat.floor_le (by positivity)
  have hfl_gt : L / 4 - 1 < (⌊L / 4⌋₊ : ℝ) := Nat.sub_one_lt_floor (L / 4)
  have hK_le_half : ((2 * m_b + 2 : ℕ) : ℝ) ≤ L / 2 := by
    have hc : ((2 * m_b + 2 : ℕ) : ℝ) = 2 * (⌊L / 4⌋₊ : ℝ) := by
      rw [hK_eq]; push_cast; ring
    linarith
  have hL_le_4K : L ≤ 4 * ((2 * m_b + 2 : ℕ) : ℝ) := by
    have hc : ((2 * m_b + 2 : ℕ) : ℝ) = 2 * (⌊L / 4⌋₊ : ℝ) := by
      rw [hK_eq]; push_cast; ring
    linarith
  have hsL : ∀ i : ℕ, i < 2 * m_b + 2 → ‖s + (i : ℂ)‖ ≤ L := by
    intro i hi
    have hi_le : (i : ℝ) + 1 ≤ ((2 * m_b + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hi)
    have hre_nn : 0 ≤ 2 * σ + (i : ℝ) := by positivity
    have hrw : s + (i : ℂ) = ((2 * σ + (i : ℝ) : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by
      dsimp only [s]; push_cast; ring
    rw [hrw]
    have ht := norm_add_le ((2 * σ + (i : ℝ) : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg hre_nn, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
    linarith
  have hN_le_2L : ((M₂ - M₁ : ℕ) : ℝ) ≤ 2 * L := by
    have hsub : ((M₂ - M₁ : ℕ) : ℝ) = (M₂ : ℝ) - (M₁ : ℝ) := Nat.cast_sub hM12
    have h2Xb : ((2 * X : ℕ) : ℝ) / (b : ℝ) = 2 * L := by dsimp only [L]; push_cast; ring
    linarith [hM2_hi, hM1_lo, hL_ge1, h2Xb]
  have hrem_scale : ((M₂ - M₁ : ℕ) : ℝ) ≤ (2 * Real.pi) ^ (2 * m_b + 2) := by
    have h8 : 8 * ((2 * m_b + 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * m_b + 2) := by
      exact_mod_cast eight_mul_le_four_pow hK_ge2
    have hpi4 : (4 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
    have h4pi : (4 : ℝ) ^ (2 * m_b + 2) ≤ (2 * Real.pi) ^ (2 * m_b + 2) :=
      pow_le_pow_left₀ (by norm_num) hpi4 _
    linarith
  -- Apply `norm_complex_euler_maclaurin_Ico_le` to `logPowerTower s 0 1`:
  have htower_bd : ∀ j : ℕ, j ≤ 2 * m_b + 2 →
      ∀ x ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ)),
        ‖logPowerTower s 0 1 j x‖ ≤ L ^ (-(2 * σ)) := by
    intro j hj x hx
    have hx_ge_L : L ≤ x := hM1_lo.trans hx.1
    have hx_pos : 0 < x := lt_of_lt_of_le hL_pos hx_ge_L
    obtain ⟨ha0, hb_bd⟩ := norm_logPowerCoeff_plain hL_pos.le hsL j hj
    unfold logPowerTower
    dsimp only
    rw [ha0, zero_mul, zero_add, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      show (-s - (j : ℂ)).re = -(2 * σ) - (j : ℝ) by simp [s]]
    have hrpow : x ^ (-(2 * σ) - (j : ℝ)) ≤ L ^ (-(2 * σ) - (j : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL_pos hx_ge_L
        (by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith)
    calc ‖(logPowerCoeff s 0 1 j).2‖ * x ^ (-(2 * σ) - (j : ℝ))
        ≤ L ^ j * L ^ (-(2 * σ) - (j : ℝ)) :=
          mul_le_mul hb_bd hrpow (Real.rpow_nonneg hx_pos.le _) (pow_nonneg hL_pos.le j)
      _ = L ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast L j, ← Real.rpow_add hL_pos]
          ring_nf
  have hem_raw := norm_complex_euler_maclaurin_Ico_le hM12
    (fun j x hx => hasDerivAt_logPowerTower j (lt_of_lt_of_le hM1_pos hx.1))
    (Real.rpow_nonneg hL_pos.le _) htower_bd hrem_scale
  have hF0_eq : ∀ x : ℝ, logPowerTower s 0 1 0 x = (x : ℂ) ^ (-s) := fun x => by
    simp [logPowerTower, logPowerCoeff]
  simp_rw [hF0_eq, Complex.ofReal_natCast] at hem_raw
  -- Endpoint integral discrepancies on `[X / b, M₁]` and `[2 X / b, M₂]`:
  have hcont_fn : ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume A B := fun A B hA hAB =>
    ((continuousOn_ofReal_cpow_Ici_pos_opt (-s) (lt_of_lt_of_le zero_lt_one hA)).mono
      Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hAB
  have hend_bound : ∀ (Y : ℕ), X ≤ Y →
      let M := (Y - 1) / b + 1
      ‖∫ u in ((Y : ℝ) / (b : ℝ))..(M : ℝ), (u : ℂ) ^ (-s)‖ ≤ L ^ (-(2 * σ)) := by
    intro Y hXY M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds_opt hb1 (le_trans hbX hXY)
    have hYb_ge : L ≤ (Y : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hXY) hb_pos.le
    have hf_u : ∀ u ∈ Set.uIoc ((Y : ℝ) / (b : ℝ)) (M : ℝ),
        ‖(u : ℂ) ^ (-s)‖ ≤ L ^ (-(2 * σ)) := fun u hu => by
      rw [Set.uIoc_of_le hM_lo] at hu
      have hu_ge : L ≤ u := hYb_ge.trans hu.1.le
      have hu0 : 0 < u := lt_of_lt_of_le hL_pos hu_ge
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
      exact Real.rpow_le_rpow_of_nonpos hL_pos hu_ge (by linarith)
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const hf_u
    rw [abs_of_nonneg (sub_nonneg.mpr hM_lo)] at hm
    calc ‖∫ u in ((Y : ℝ) / (b : ℝ))..(M : ℝ), (u : ℂ) ^ (-s)‖
        ≤ L ^ (-(2 * σ)) * ((M : ℝ) - (Y : ℝ) / (b : ℝ)) := hm
      _ ≤ L ^ (-(2 * σ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hL_pos.le _)
      _ = L ^ (-(2 * σ)) := mul_one _
  have hle_2 : L ≤ (2 * (X : ℝ)) / (b : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hb_pos.le
  have hint_exact :
      (b : ℂ) ^ (-s) * (∫ u in L..((2 * (X : ℝ)) / (b : ℝ)), (u : ℂ) ^ (-s)) =
        CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) := by
    have hd_prim : ∀ u ∈ Set.uIcc L ((2 * (X : ℝ)) / (b : ℝ)),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hL_pos hu.1
      exact ((hasDerivAt_ofReal_cpow_const_pos_opt (c := 1 - s) hu0).div_const (1 - s)).congr_deriv
        (by rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
      (hcont_fn L ((2 * (X : ℝ)) / (b : ℝ)) hL_ge1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have hb_cancel : (b : ℂ) ^ (1 - s) = (b : ℂ) ^ (-s) * (b : ℂ) := by
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hbc_ne, Complex.cpow_one]
    have hb_ns_ne : (b : ℂ) ^ (-s) ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos] at hn
      exact (Real.rpow_pos_of_pos hb_pos _).ne' hn
    dsimp only [L]
    rw [ofReal_div_cpow_opt hX_pos hb_pos (1 - s),
      ofReal_div_cpow_opt h2X_pos hb_pos (1 - s),
      ofReal_mul_cpow_opt zero_lt_two hX_pos (1 - s)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    rw [hb_cancel, CriticalBorn.dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [hbc_ne, hb_ns_ne, h1s_ne]; try ring
  have h2Xb_ge1 : (1 : ℝ) ≤ (2 * (X : ℝ)) / (b : ℝ) := hL_ge1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_fn L (M₁ : ℝ) hL_ge1 hM1_lo)
    (hcont_fn (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_fn L ((2 * (X : ℝ)) / (b : ℝ)) hL_ge1 hle_2)
    (hcont_fn ((2 * (X : ℝ)) / (b : ℝ)) (M₂ : ℝ) h2Xb_ge1
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hM2_lo))
  have hint_diff : (∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
      (∫ u in L..((2 * (X : ℝ)) / (b : ℝ)), (u : ℂ) ^ (-s)) =
      (∫ u in ((2 * (X : ℝ)) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
        (∫ u in L..(M₁ : ℝ), (u : ℂ) ^ (-s)) := by
    linear_combination hsplit_a - hsplit_b
  have he1 := hend_bound X le_rfl
  have he2 := hend_bound (2 * X) (by omega)
  dsimp only at he1 he2
  rw [Nat.cast_mul, Nat.cast_ofNat] at he2
  have htot_inner :
      ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
          ∫ u in L..((2 * (X : ℝ)) / (b : ℝ)), (u : ℂ) ^ (-s)‖ ≤
        14 * L ^ (-(2 * σ)) := by
    have htri1 := norm_add_le
      ((∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s))
      ((∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
        ∫ u in L..((2 * (X : ℝ)) / (b : ℝ)), (u : ℂ) ^ (-s))
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_sub_le
      (∫ u in ((2 * (X : ℝ)) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s))
      (∫ u in L..(M₁ : ℝ), (u : ℂ) ^ (-s))
    rw [← hint_diff] at htri2
    dsimp only [L] at he1
    linarith
  have hlhs_eq :
      (b : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
          CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) =
        (b : ℂ) ^ (-s) * ((∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
          ∫ u in L..((2 * (X : ℝ)) / (b : ℝ)), (u : ℂ) ^ (-s)) := by
    rw [mul_sub, hint_exact]
  have hb_norm : ‖(b : ℂ) ^ (-s)‖ = (b : ℝ) ^ (-(2 * σ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos,
      Complex.neg_re, hs_re]
  have hprod0 : (b : ℝ) ^ (-(2 * σ)) * L ^ (-(2 * σ)) = (X : ℝ) ^ (-(2 * σ)) := by
    dsimp only [L]
    rw [← Real.mul_rpow hb_pos.le hL_pos.le, mul_div_cancel₀ _ hb_pos.ne']
  rw [hlhs_eq, norm_mul, hb_norm]
  calc (b : ℝ) ^ (-(2 * σ)) *
        ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
          ∫ u in L..((2 * (X : ℝ)) / (b : ℝ)), (u : ℂ) ^ (-s)‖
      ≤ (b : ℝ) ^ (-(2 * σ)) * (14 * L ^ (-(2 * σ))) :=
        mul_le_mul_of_nonneg_left htot_inner (Real.rpow_nonneg hb_pos.le _)
    _ = 14 * ((b : ℝ) ^ (-(2 * σ)) * L ^ (-(2 * σ))) := by ring
    _ = 14 * (X : ℝ) ^ (-(2 * σ)) := by rw [hprod0]

/-- Coupled-order Euler–Maclaurin approximation on a logarithmic divisor fiber `(log m) m^{-s}`
(`1 ≤ d ≤ X`, `8 ≤ X / d`, `|ω| ≤ (X / d) / 2`). -/
private lemma fiber_log_cpow_sum_approx_coupledEM
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X)
    (hLd8 : (8 : ℝ) ≤ (X : ℝ) / (d : ℝ))
    (hω_Ld : |ω| ≤ ((X : ℝ) / (d : ℝ)) / 2) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / d + 1
    let M₂ := (2 * X - 1) / d + 1
    let c_mode : ℂ := -1 / (1 - s) +
      (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
    ‖(d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
            ((1 / (d : ℝ) : ℝ) : ℂ)))‖ ≤
      28 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
  intro s M₁ M₂ c_mode
  set L : ℝ := (X : ℝ) / (d : ℝ)
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_lt1 : s.re < 1 := by linarith only [hs_re, hσ1]
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have h2s_ne : (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := two_cpow_one_sub_sub_one_ne_zero_opt hs_lt1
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
  obtain ⟨hM1_ge1, hM1_lo, _⟩ := fibreStart_bounds_opt hd1 hdX
  obtain ⟨_, hM2_lo, hM2_hi⟩ := fibreStart_bounds_opt hd1 hd2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_ge1
  have hM2_le_4X : (M₂ : ℝ) ≤ 4 * (X : ℝ) := by
    have h2Xd : ((2 * X : ℕ) : ℝ) / (d : ℝ) ≤ 2 * (X : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact div_le_self (by positivity) (Nat.one_le_cast.mpr hd1)
    linarith only [hM2_hi, h2Xd, hX_ge1]
  -- Adaptive Euler–Maclaurin order `m_d := ⌊L / 4⌋₊ - 1 ≥ 1`:
  set m_d : ℕ := ⌊L / 4⌋₊ - 1
  have hfl_ge2 : 2 ≤ ⌊L / 4⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hK_eq : 2 * m_d + 2 = 2 * ⌊L / 4⌋₊ := by dsimp only [m_d]; omega
  have hK_ge2 : 2 ≤ 2 * m_d + 2 := by omega
  have hfl_le : (⌊L / 4⌋₊ : ℝ) ≤ L / 4 := Nat.floor_le (by positivity)
  have hfl_gt : L / 4 - 1 < (⌊L / 4⌋₊ : ℝ) := Nat.sub_one_lt_floor (L / 4)
  have hK_le_half : ((2 * m_d + 2 : ℕ) : ℝ) ≤ L / 2 := by
    have hc : ((2 * m_d + 2 : ℕ) : ℝ) = 2 * (⌊L / 4⌋₊ : ℝ) := by
      rw [hK_eq]; push_cast; ring
    linarith
  have hL_le_4K : L ≤ 4 * ((2 * m_d + 2 : ℕ) : ℝ) := by
    have hc : ((2 * m_d + 2 : ℕ) : ℝ) = 2 * (⌊L / 4⌋₊ : ℝ) := by
      rw [hK_eq]; push_cast; ring
    linarith
  have hsL : ∀ i : ℕ, i < 2 * m_d + 2 → ‖s + (i : ℂ)‖ ≤ L := by
    intro i hi
    have hi_le : (i : ℝ) + 1 ≤ ((2 * m_d + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hi)
    have hre_nn : 0 ≤ 2 * σ + (i : ℝ) := by positivity
    have hrw : s + (i : ℂ) = ((2 * σ + (i : ℝ) : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by
      dsimp only [s]; push_cast; ring
    rw [hrw]
    have ht := norm_add_le ((2 * σ + (i : ℝ) : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg hre_nn, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
    linarith
  have hN_le_2L : ((M₂ - M₁ : ℕ) : ℝ) ≤ 2 * L := by
    have hsub : ((M₂ - M₁ : ℕ) : ℝ) = (M₂ : ℝ) - (M₁ : ℝ) := Nat.cast_sub hM12
    have h2Xd : ((2 * X : ℕ) : ℝ) / (d : ℝ) = 2 * L := by dsimp only [L]; push_cast; ring
    linarith [hM2_hi, hM1_lo, hL_ge1, h2Xd]
  have hrem_scale : ((M₂ - M₁ : ℕ) : ℝ) ≤ (2 * Real.pi) ^ (2 * m_d + 2) := by
    have h8 : 8 * ((2 * m_d + 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * m_d + 2) := by
      exact_mod_cast eight_mul_le_four_pow hK_ge2
    have hpi4 : (4 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
    have h4pi : (4 : ℝ) ^ (2 * m_d + 2) ≤ (2 * Real.pi) ^ (2 * m_d + 2) :=
      pow_le_pow_left₀ (by norm_num) hpi4 _
    linarith
  -- Apply `norm_complex_euler_maclaurin_Ico_le` to `logPowerTower s 1 0`:
  have htower_bd : ∀ j : ℕ, j ≤ 2 * m_d + 2 →
      ∀ x ∈ Set.Icc (M₁ : ℝ) ((M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ)),
        ‖logPowerTower s 1 0 j x‖ ≤ 2 * Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) := by
    intro j hj x hx
    have hx_ge_L : L ≤ x := hM1_lo.trans hx.1
    have hx_pos : 0 < x := lt_of_lt_of_le hL_pos hx_ge_L
    have hx_ge1 : 1 ≤ x := hL_ge1.trans hx_ge_L
    have hx_hi : x ≤ 4 * (X : ℝ) := by
      have hM2_eq : (M₁ : ℝ) + ((M₂ - M₁ : ℕ) : ℝ) = (M₂ : ℝ) := by
        rw [Nat.cast_sub hM12]; ring
      linarith [hx.2, hM2_eq, hM2_le_4X]
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
    have hlog_le : Real.log x ≤ Real.log (4 * (X : ℝ)) := Real.log_le_log hx_pos hx_hi
    obtain ⟨ha_bd, hb_bd⟩ := norm_logPowerCoeff_log hL_pos (by linarith) hsL j hj
    unfold logPowerTower
    dsimp only
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      show (-s - (j : ℂ)).re = -(2 * σ) - (j : ℝ) by simp [s]]
    have hlin_bd :
        ‖(logPowerCoeff s 1 0 j).1 * (Real.log x : ℂ) + (logPowerCoeff s 1 0 j).2‖ ≤
          2 * Real.log (4 * (X : ℝ)) * L ^ j := by
      have ht := norm_add_le ((logPowerCoeff s 1 0 j).1 * (Real.log x : ℂ))
        (logPowerCoeff s 1 0 j).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn] at ht
      have hm1 : ‖(logPowerCoeff s 1 0 j).1‖ * Real.log x ≤
          L ^ j * Real.log (4 * (X : ℝ)) :=
        mul_le_mul ha_bd hlog_le hlog_nn (pow_nonneg hL_pos.le j)
      have hm2 : ‖(logPowerCoeff s 1 0 j).2‖ ≤ L ^ j * Real.log (4 * (X : ℝ)) := by
        calc ‖(logPowerCoeff s 1 0 j).2‖ ≤ L ^ j * 1 := by rw [mul_one]; exact hb_bd
          _ ≤ L ^ j * Real.log (4 * (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog4X_ge1 (pow_nonneg hL_pos.le j)
      linarith
    have hrpow : x ^ (-(2 * σ) - (j : ℝ)) ≤ L ^ (-(2 * σ) - (j : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL_pos hx_ge_L
        (by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith)
    calc ‖(logPowerCoeff s 1 0 j).1 * (Real.log x : ℂ) + (logPowerCoeff s 1 0 j).2‖ *
            x ^ (-(2 * σ) - (j : ℝ))
        ≤ (2 * Real.log (4 * (X : ℝ)) * L ^ j) * L ^ (-(2 * σ) - (j : ℝ)) :=
          mul_le_mul hlin_bd hrpow (Real.rpow_nonneg hx_pos.le _) (by positivity)
      _ = 2 * Real.log (4 * (X : ℝ)) * (L ^ j * L ^ (-(2 * σ) - (j : ℝ))) := by ring
      _ = 2 * Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast L j, ← Real.rpow_add hL_pos]
          ring_nf
  have hem_raw := norm_complex_euler_maclaurin_Ico_le hM12
    (fun j x hx => hasDerivAt_logPowerTower j (lt_of_lt_of_le hM1_pos hx.1))
    (by positivity) htower_bd hrem_scale
  let fn : ℝ → ℂ := fun u => (Real.log u : ℂ) * (u : ℂ) ^ (-s)
  have hF0_eq : ∀ x : ℝ, logPowerTower s 1 0 0 x = fn x := fun x => by
    simp [logPowerTower, logPowerCoeff, fn]
  simp_rw [hF0_eq] at hem_raw
  have hcont_fn : ∀ A B : ℝ, 1 ≤ A → A ≤ B → IntervalIntegrable fn volume A B := fun A B hA hAB =>
    (((continuousOn_ofReal_log_Ici_pos_opt (lt_of_lt_of_le zero_lt_one hA)).mul
      (continuousOn_ofReal_cpow_Ici_pos_opt (-s) (lt_of_lt_of_le zero_lt_one hA))).mono
        Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hAB
  have hend_bound : ∀ (Y : ℕ), X ≤ Y → Y ≤ 2 * X →
      let M := (Y - 1) / d + 1
      ‖∫ u in ((Y : ℝ) / (d : ℝ))..(M : ℝ), fn u‖ ≤
        2 * Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) := by
    intro Y hXY _ M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds_opt hd1 (le_trans hdX hXY)
    have hYd_ge : L ≤ (Y : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hXY) hd_pos.le
    have hM_le_M2 : M ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    have hM_le_4X : (M : ℝ) ≤ 4 * (X : ℝ) :=
      (by exact_mod_cast hM_le_M2 : (M : ℝ) ≤ (M₂ : ℝ)).trans hM2_le_4X
    have hf_u : ∀ u ∈ Set.uIoc ((Y : ℝ) / (d : ℝ)) (M : ℝ),
        ‖fn u‖ ≤ Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) := fun u hu => by
      rw [Set.uIoc_of_le hM_lo] at hu
      have hu_ge : L ≤ u := hYd_ge.trans hu.1.le
      have hu0 : 0 < u := lt_of_lt_of_le hL_pos hu_ge
      have hu_ge1 : 1 ≤ u := hL_ge1.trans hu_ge
      dsimp only [fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu_ge1),
        Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
      exact mul_le_mul (Real.log_le_log hu0 (hu.2.trans hM_le_4X))
        (Real.rpow_le_rpow_of_nonpos hL_pos hu_ge (by linarith))
        (Real.rpow_nonneg hu0.le _) (by positivity)
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const hf_u
    rw [abs_of_nonneg (sub_nonneg.mpr hM_lo)] at hm
    have h1 : Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) * ((M : ℝ) - (Y : ℝ) / (d : ℝ)) ≤
        Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hnn : 0 ≤ Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) := by positivity
    linarith
  have hle_2 : L ≤ (2 * (X : ℝ)) / (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hd_pos.le
  have hint_exact :
      (d : ℂ) ^ (-s) * (∫ u in L..((2 * (X : ℝ)) / (d : ℝ)), fn u) =
        CriticalBorn.dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
            ((1 / (d : ℝ) : ℝ) : ℂ))) := by
    let H_prim : ℝ → ℂ := fun y =>
      (y : ℂ) ^ (1 - s) * (Real.log y : ℂ) / (1 - s) - (y : ℂ) ^ (1 - s) / (1 - s) ^ 2
    have hd_prim : ∀ u ∈ Set.uIcc L ((2 * (X : ℝ)) / (d : ℝ)),
        HasDerivAt H_prim (fn u) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hL_pos hu.1
      have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      have hd_pow := hasDerivAt_ofReal_cpow_const_pos_opt (c := 1 - s) hu0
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
      (hcont_fn L ((2 * (X : ℝ)) / (d : ℝ)) hL_ge1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have hlog_q1 : Real.log L = Real.log (X : ℝ) - Real.log (d : ℝ) :=
      Real.log_div hX_pos.ne' hd_pos.ne'
    have hlog_q2 : Real.log ((2 * (X : ℝ)) / (d : ℝ)) =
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
    rw [hlog_q1, hlog_q2]
    dsimp only [L]
    rw [ofReal_div_cpow_opt hX_pos hd_pos (1 - s),
      ofReal_div_cpow_opt h2X_pos hd_pos (1 - s),
      ofReal_mul_cpow_opt zero_lt_two hX_pos (1 - s)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    rw [hd_cancel, CriticalBorn.dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    push_cast
    field_simp [hdc_ne, hd_ns_ne, h1s_ne, h2s_ne]; try ring
  have h2Xd_ge1 : (1 : ℝ) ≤ (2 * (X : ℝ)) / (d : ℝ) := hL_ge1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_fn L (M₁ : ℝ) hL_ge1 hM1_lo)
    (hcont_fn (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_fn L ((2 * (X : ℝ)) / (d : ℝ)) hL_ge1 hle_2)
    (hcont_fn ((2 * (X : ℝ)) / (d : ℝ)) (M₂ : ℝ) h2Xd_ge1
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hM2_lo))
  have hint_diff : (∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
      (∫ u in L..((2 * (X : ℝ)) / (d : ℝ)), fn u) =
      (∫ u in ((2 * (X : ℝ)) / (d : ℝ))..(M₂ : ℝ), fn u) -
        (∫ u in L..(M₁ : ℝ), fn u) := by
    linear_combination hsplit_a - hsplit_b
  have he1 := hend_bound X le_rfl (by omega)
  have he2 := hend_bound (2 * X) (by omega) le_rfl
  dsimp only at he1 he2
  rw [Nat.cast_mul, Nat.cast_ofNat] at he2
  have htot_inner :
      ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
          ∫ u in L..((2 * (X : ℝ)) / (d : ℝ)), fn u‖ ≤
        28 * Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ)) := by
    have htri1 := norm_add_le
      ((∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u)
      ((∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
        ∫ u in L..((2 * (X : ℝ)) / (d : ℝ)), fn u)
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_sub_le
      (∫ u in ((2 * (X : ℝ)) / (d : ℝ))..(M₂ : ℝ), fn u)
      (∫ u in L..(M₁ : ℝ), fn u)
    rw [← hint_diff] at htri2
    dsimp only [L] at he1
    linarith
  have hlhs_eq :
      (d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
          CriticalBorn.dyadicSmoothMode s X *
            ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
              ((1 / (d : ℝ) : ℝ) : ℂ))) =
        (d : ℂ) ^ (-s) * ((∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
          ∫ u in L..((2 * (X : ℝ)) / (d : ℝ)), fn u) := by
    rw [mul_sub, hint_exact]
  have hd_norm : ‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-(2 * σ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
      Complex.neg_re, hs_re]
  have hprod0 : (d : ℝ) ^ (-(2 * σ)) * L ^ (-(2 * σ)) = (X : ℝ) ^ (-(2 * σ)) := by
    dsimp only [L]
    rw [← Real.mul_rpow hd_pos.le hL_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  change ‖(d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - _‖ ≤ _
  rw [hlhs_eq, norm_mul, hd_norm]
  calc (d : ℝ) ^ (-(2 * σ)) *
        ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
          ∫ u in L..((2 * (X : ℝ)) / (d : ℝ)), fn u‖
      ≤ (d : ℝ) ^ (-(2 * σ)) * (28 * Real.log (4 * (X : ℝ)) * L ^ (-(2 * σ))) :=
        mul_le_mul_of_nonneg_left htot_inner (Real.rpow_nonneg hd_pos.le _)
    _ = 28 * Real.log (4 * (X : ℝ)) * ((d : ℝ) ^ (-(2 * σ)) * L ^ (-(2 * σ))) := by ring
    _ = 28 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by rw [hprod0]

/-- **Fiber-adaptive coupled-order Euler–Maclaurin Type-I decoupling across `|ω| ≤ (1 / 64) · X / (U V)`
(`0 < σ < 1 / 2`, `U, V ≥ 1`, `256 U V ≤ X`):**
eliminates all higher-derivative `(U V)^K X^{-(K - 1)}` blow-up up to linear fiber height
`|ω| ≤ (1 / 64) · X / (U V)`, keeping the Type-I error flat at `O(log(4 X) U V X^{-2σ})`. -/
theorem norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_coupledEM
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_EM : ℝ, 0 < C_EM ∧
      ∀ (ω : ℝ) {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 256 * U * V ≤ X →
        |ω| ≤ (1 / 64 : ℝ) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_EM * Real.log (4 * (X : ℝ)) *
            ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
  obtain ⟨C_BV, hC_BV1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  set C_EM : ℝ := 2048 * C_BV
  refine ⟨C_EM, by dsimp only [C_EM]; positivity, ?_⟩
  intro ω U V X hU1 hV1 h256UVX hω_lo s
  have h32UVX : 32 * U * V ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  have h2X1 : 1 ≤ 2 * X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hUV_pos : (0 : ℝ) < ((U * V : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hU1 hV1)
  have hsupp_jc : ∀ d : ℕ, 32 * V < d → jetClearedMoebius V d = 0 := by
    intro d hd_gt
    change (if d = 0 then _ else _) = 0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨hjet0, hjet1⟩ := jetClearedMoebius_doubleJet_annihilation hV1
  have hLb_bounds : ∀ {k : ℕ}, 1 ≤ k → k ≤ 32 * U * V →
      (8 : ℝ) ≤ (X : ℝ) / (k : ℝ) ∧ |ω| ≤ ((X : ℝ) / (k : ℝ)) / 2 := by
    intro k hk1 hk_hi
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_le : (k : ℝ) ≤ 32 * ((U * V : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ ((32 * U * V : ℕ) : ℝ) := Nat.cast_le.mpr hk_hi
      push_cast at this ⊢; linarith
    have h256_r : 256 * ((U * V : ℕ) : ℝ) ≤ (X : ℝ) := by
      have : ((256 * U * V : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr h256UVX
      push_cast at this ⊢; linarith
    have hquot_ge : (X : ℝ) / (32 * ((U * V : ℕ) : ℝ)) ≤ (X : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left hX_pos.le hk_pos hk_le
    refine ⟨?_, ?_⟩
    · have h8 : (8 : ℝ) ≤ (X : ℝ) / (32 * ((U * V : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact h8.trans hquot_ge
    · calc |ω| ≤ (1 / 64 : ℝ) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) := hω_lo
        _ = ((X : ℝ) / (32 * ((U * V : ℕ) : ℝ))) / 2 := by
            field_simp [hUV_pos.ne']; try ring
        _ ≤ ((X : ℝ) / (k : ℝ)) / 2 := div_le_div_of_nonneg_right hquot_ge zero_le_two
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
          rcases Finset.mem_sigma.mp hsig with ⟨hb_icc, hanti⟩
          have hx_ge1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hb_icc).1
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
        448 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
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
            |G b| * (14 * (X : ℝ) ^ (-(2 * σ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
          obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb
          obtain ⟨h8, hω2⟩ := hLb_bounds hb1 hb_hi
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (fiber_cpow_sum_approx_coupledEM hσ0 hσ1 ω hb1 (le_trans hb_hi h32UVX) h8 hω2)
            (abs_nonneg _)
      _ = (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) * (14 * (X : ℝ) ^ (-(2 * σ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (32 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ)) *
            (14 * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_right hG_sum_one (by positivity)
      _ = 448 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by ring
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
        896 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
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
              (28 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
          have hd_32UV : d ≤ 32 * U * V := by nlinarith only [hd_hi, hU1]
          obtain ⟨h8, hω2⟩ := hLb_bounds hd1 hd_32UV
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (fiber_log_cpow_sum_approx_coupledEM hσ0 hσ1 ω hd1 (le_trans hd_32UV h32UVX) h8 hω2)
            (abs_nonneg _)
      _ = (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|) *
            (28 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (32 * C_BV * ((U * V : ℕ) : ℝ)) *
            (28 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_right hV_sum_one
            (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
              linarith))) (Real.rpow_nonneg hX_pos.le _))
      _ = 896 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by ring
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
  dsimp only [C_EM]
  have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) := by
    have : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    exact Real.log_nonneg (by linarith)
  have hA : 0 ≤ C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
    positivity
  linarith

/-! ### Part 2: Optimal Height-Uniform Over-Height Type-I Bound and Saturation of `u + v < 1 - α` -/

/-- **Optimal (`K = ∞`) height-uniform over-height Type-I bound (`0 < σ < 1 / 2`, `256 U V ≤ X`,
`|ω| ≤ (π / 24) · X / (U V)`):**
matching coupled-order Euler–Maclaurin (`|ω| ≤ (1 / 64) · X / (U V)`) with over-height
Kuzmin–Landau (`(1 / 64) · X / (U V) < |ω| ≤ (π / 24) · X / (U V)`) eliminates the fractional
crossover penalty `X^{1/(K+1)} (U V)^{K/(K+1)}` completely, bounding the Type-I error uniformly
across **all** `|ω| ≤ (π / 24) · X / (U V)` (including `ω = 0`) by
`C_opt (log(4 X))³ U V X^{-2σ}`. -/
theorem norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_opt : ℝ, 0 < C_opt ∧
      ∀ (ω : ℝ) {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 256 * U * V ≤ X →
        |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
  obtain ⟨C_EM, hCEM_pos, hCEM⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_coupledEM hσ0 hσ1
  obtain ⟨C_KL, hCKL_pos, hCKL⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_kuzminLandau hσ0 hσ1
  set C_opt : ℝ := max C_EM (65 * C_KL)
  refine ⟨C_opt, lt_of_lt_of_le hCEM_pos (le_max_left _ _), ?_⟩
  intro ω U V X hU1 hV1 h256UVX hω_hi s
  have h32UVX : 32 * U * V ≤ X := by nlinarith only [h256UVX]
  have hX1 : 1 ≤ X := by nlinarith only [hU1, hV1, h32UVX]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hUV_pos : (0 : ℝ) < ((U * V : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hU1 hV1)
  have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  by_cases hle : |ω| ≤ (1 / 64 : ℝ) * ((X : ℝ) / ((U * V : ℕ) : ℝ))
  · have hb := hCEM ω hU1 hV1 h256UVX hle
    have hlog_le3 : Real.log (4 * (X : ℝ)) ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by
      have hsq : 1 ≤ (Real.log (4 * (X : ℝ))) ^ 2 := one_le_pow₀ hlog_ge1
      nlinarith only [hlog_ge1, hsq]
    have hC_le : C_EM ≤ C_opt := le_max_left _ _
    calc ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ C_EM * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := hb
      _ ≤ C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hC_le hlog_le3 (by positivity) (by positivity))
              hUV_pos.le)
            (Real.rpow_nonneg hX_pos.le _)
  · have hgt : (1 / 64 : ℝ) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) < |ω| := not_le.mp hle
    have hω_pos : 0 < |ω| := lt_trans (by positivity) hgt
    have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
    have hb := hCKL hω_ne hU1 hV1 h32UVX hω_hi
    have hdiv_le : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤
        64 * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
      have h1 : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤
          (X : ℝ) ^ (1 - 2 * σ) / ((1 / 64 : ℝ) * ((X : ℝ) / ((U * V : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hgt.le
      refine h1.trans_eq ?_
      have hX_split : (X : ℝ) ^ (1 - 2 * σ) = (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
        conv_lhs => rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos,
          Real.rpow_one]
      rw [hX_split]
      field_simp [hX_pos.ne', hUV_pos.ne']; try ring
    have hC_le : 65 * C_KL ≤ C_opt := le_max_right _ _
    calc ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ C_KL * (Real.log (4 * (X : ℝ))) ^ 3 *
            (65 * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))) :=
          hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = (65 * C_KL) * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by ring
      _ ≤ C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (by positivity))
              hUV_pos.le)
            (Real.rpow_nonneg hX_pos.le _)

/-- **Saturation of the full optimal Dirichlet-hyperbola cone `u + v < 1 - α` across ALL `0 ≤ α < 1`
and ALL over-height trajectories `|ω(X)| ≤ (π / 24) · X / (U_X V_X)` (`0 < σ < 1 / 2`):**
removes both the `u + v < 1 - 2α` (order `1`) and `u + v < 1 - (3 / 2) α` (order `2`) over-height
restrictions completely. -/
theorem zetaFree_uniform_overHeight_typeI_tendsto_zero_optimal
    {σ α u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 ≤ α) (_hα1 : α < 1)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α)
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
  obtain ⟨C_opt, hCopt_pos, hCopt⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal hσ0 hσ1
  set δ : ℝ := (1 - α) - (u + v)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have huv_lt1 : u + v < 1 := by linarith
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto (fun X : ℕ => C_opt * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ))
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
    simpa only [mul_zero] using h2.const_mul C_opt
  have hlim_256 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with X hX1
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop 2, hlim_256.eventually_ge_atTop 256, hω]
      with X hX2 hX256 hωX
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
    have h256UV : 256 * U_X * V_X ≤ X := by
      have hr : ((256 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast
        calc (256 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
            = (256 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
              mul_le_mul hX256 hUV_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
      exact Nat.cast_le.mp hr
    have hb := hCopt (ω X) (le_max_left 1 _) (le_max_left 1 _) h256UV hωX
    have hexp_eq :
        (X : ℝ) ^ (-(1 - 2 * σ - α)) * ((X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ))) =
          1 / (X : ℝ) ^ δ := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]
      congr 1; dsimp only [δ]; ring
    calc (X : ℝ) ^ (-(1 - 2 * σ - α)) *
          ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I) X‖
        ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) *
            (C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
              ((U_X * V_X : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hX_pos.le _)
      _ ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) *
            (C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hUV_rpow (by positivity))
              (Real.rpow_nonneg hX_pos.le _))
            (Real.rpow_nonneg hX_pos.le _)
      _ = C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (-(1 - 2 * σ - α)) * ((X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ)))) := by ring
      _ = C_opt * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ) := by rw [hexp_eq]; ring

/-- **Full critical-line Dirichlet-hyperbola triangle (`u > 0, v > 0, u + v < 1 / 2`) super-square-root
(`α = 1 / 2`) over-height Type-I vanishing (`0 < σ < 1 / 2`):**
unlocks the entire upper half `1 / 4 ≤ u + v < 1 / 2` (including classical symmetric Vaughan
cutoffs `u = v = 1 / 5`) that was inaccessible at second order. -/
theorem zetaFree_uniform_overHeight_typeI_superSqrt_optimalTriangle
    {σ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (ω : ℕ → ℝ)
    (hω : ∀ᶠ X : ℕ in atTop,
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      |ω X| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ))) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      let s := ((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I
      (X : ℝ) ^ (-(1 / 2 - 2 * σ)) *
        ‖jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X‖)
      atTop (𝓝 0) := by
  have h := zetaFree_uniform_overHeight_typeI_tendsto_zero_optimal
    (α := 1 / 2) hσ0 hσ1 (by norm_num) (by norm_num) hu0 hv0 (by linarith) ω hω
  simpa only [show (1 : ℝ) - 2 * σ - 1 / 2 = 1 / 2 - 2 * σ by ring] using h

/-! ### Part 3: Optimal-Cone Growing-Clock Vanishing and Sliding Unit-Window Equivalence Without `θ / 2` Dilution -/

/-- Shifted unit-window mean square `(1 / 2) ∫_{τ - 1}^{τ + 1} ‖jetClearedDyadicTypeIMode U V (2σ - i k₀ t) X - dyadicSmoothMode (2σ - i k₀ t) X‖² dt`
centered at clock shift `τ ∈ ℝ`. -/
def jetClearedTypeIShiftedUnitMeanSq (σ : ℝ) (k₀ : ℤ) (U V X : ℕ) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ t in (τ - 1)..(τ + 1),
      ‖jetClearedDyadicTypeIMode U V
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2

/-- Shifted unit-window mean square `(1 / 2) ∫_{τ - 1}^{τ + 1} ‖jetClearedDyadicTypeIIMode U V (2σ - i k₀ t) X‖² dt`
centered at clock shift `τ ∈ ℝ`. -/
def jetClearedTypeIIShiftedUnitMeanSq (σ : ℝ) (k₀ : ℤ) (U V X : ℕ) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ t in (τ - 1)..(τ + 1),
      ‖jetClearedDyadicTypeIIMode U V
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2

/-- Shifted unit-window mean square `(1 / 2) ∫_{τ - 1}^{τ + 1} ‖dyadicVonMangoldtMode (2σ - i k₀ t) X - dyadicSmoothMode (2σ - i k₀ t) X‖² dt`
centered at clock shift `τ ∈ ℝ`. -/
def fullDyadicVonMangoldtShiftedUnitMeanSq (σ : ℝ) (k₀ : ℤ) (X : ℕ) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ t in (τ - 1)..(τ + 1),
      ‖CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2

/-- **Optimal-cone (`u + v < 1 - α`) growing-clock Type-I vanishing
(`0 < σ < 1 / 2`, `k₀ ≠ 0`, `0 ≤ α < 1 / 2`, `θ < 1 - (u + v) ∨ 2α < θ`):**
widens `zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_em2` from `u + v < 1 - (3 / 2) α`
to the full Dirichlet-hyperbola cone `u + v < 1 - α`. -/
theorem zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_optimal
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (hα_half : α < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α)
    (_hθ0 : 0 ≤ θ) (hθ_reg : θ < 1 - (u + v) ∨ 2 * α < θ) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
  obtain ⟨C_opt, hCopt_pos, hCopt⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal hσ0 hσ1
  obtain ⟨C_MV, hCMV_pos, hCMV⟩ := integral_normSq_jetClearedDyadicTypeIMode_le_allHeight hσ0
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  have hk0_ge1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
    rcases lt_trichotomy k₀ 0 with hlt | rfl | hgt
    · have hk_le : (k₀ : ℝ) ≤ -1 := by exact_mod_cast (by omega : k₀ ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
    · exact absurd rfl hk₀
    · have hk_ge : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀)
      rw [abs_of_pos (by linarith)]; exact hk_ge
  have huv_lt1 : u + v < 1 := by linarith
  set δ₁ : ℝ := 2 * ((1 - α) - (u + v))
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hpoly6 : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ η) atTop (𝓝 0) := by
    intro η hη
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < η / 6)).tendsto_div_nhds_zero.comp
      h4).pow 6).const_mul ((4 : ℝ) ^ η)
    rw [zero_pow (by decide : 6 ≠ 0), mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (η / 6)) 6,
      ← Real.rpow_mul (by positivity), show η / 6 * (6 : ℕ) = η by push_cast; ring,
      Real.mul_rpow (by norm_num) hX_pos.le]
    have h4_ne : (4 : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) η).ne'
    field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos η).ne']
  have hlim_256 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  rcases hθ_reg with hθ_lo | hθ_hi
  · -- Branch 1: `θ < 1 - (u + v)` (inside the Kuzmin–Landau horizon).
    have hlim_T : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v) - θ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have hmaj : Tendsto
        (fun X : ℕ => C_opt ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ₁))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpoly6 hδ₁_pos).const_mul (C_opt ^ 2)
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2] with X _
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
      unfold jetClearedTypeIGrowingClockMeanSq
      exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2, hlim_256.eventually_ge_atTop 256,
          hlim_T.eventually_ge_atTop (24 * |(k₀ : ℝ)| / Real.pi)]
        with X hX2 hX256 hXT
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      set T_X : ℝ := (X : ℝ) ^ θ
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have hT_pos : 0 < T_X := Real.rpow_pos_of_pos hX_pos θ
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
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
      have h256UV : 256 * U_X * V_X ≤ X := by
        have hr : ((256 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast
          calc (256 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
              = (256 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
                mul_le_mul hX256 hUV_rpow (Nat.cast_nonneg _) (by positivity)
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
          g_sq t ≤ C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
            (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
        intro t ht
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hk0_pos.le).trans hT_band
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hCopt ω (le_max_left 1 _) (le_max_left 1 _) h256UV hω_hi
        have hb' : ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
            C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
          refine hb.trans ?_
          calc C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
                ((U_X * V_X : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
              ≤ C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
                  (X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hUV_rpow (by positivity))
                  (Real.rpow_nonneg hX_pos.le _)
            _ = C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
                  ((X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ))) := by ring
            _ = C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
                rw [← Real.rpow_add hX_pos]; ring_nf
        dsimp only [g_sq]; rw [hs_eq]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ _),
          ← Real.rpow_mul hX_pos.le]
        congr 1; congr 1; push_cast; ring
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
        (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const hpt_t
      rw [intervalIntegral.integral_const, smul_eq_mul, show T_X - (-T_X) = 2 * T_X by ring] at hm
      have hms_le : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X ≤
          C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
        unfold jetClearedTypeIGrowingClockMeanSq
        calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t
            ≤ (1 / (2 * T_X)) *
                ((2 * T_X) * (C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
                  (X : ℝ) ^ (2 * (u + v) - 4 * σ))) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
              field_simp [hT_pos.ne']
      have hexp_eq :
          (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 * (u + v) - 4 * σ) =
            1 / (X : ℝ) ^ δ₁ := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]
        congr 1; dsimp only [δ₁]; ring
      calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X
          ≤ (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
              (C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ)) :=
            mul_le_mul_of_nonneg_left hms_le (Real.rpow_nonneg hX_pos.le _)
        _ = C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 * (u + v) - 4 * σ)) := by ring
        _ = C_opt ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ₁) := by rw [hexp_eq]; ring
  · -- Branch 2: `2α < θ` (`α < 1 / 2`, splitting at the Kuzmin–Landau horizon `T₀`).
    set δ₂ : ℝ := min (min δ₁ (1 - 2 * α)) (min (θ - 2 * α) (1 - 2 * α + θ - (u + v)))
    have hδ₂_pos : 0 < δ₂ := by
      refine lt_min (lt_min hδ₁_pos (by linarith)) (lt_min (by linarith) ?_)
      linarith
    set C_tot : ℝ := C_opt ^ 2 + 2 * C_MV + 432 / Real.pi
    have hmaj : Tendsto
        (fun X : ℕ => C_tot * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ₂))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hpoly6 hδ₂_pos).const_mul C_tot
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2] with X _
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
      unfold jetClearedTypeIGrowingClockMeanSq
      exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2, hlim_256.eventually_ge_atTop 256]
        with X hX2 hX256
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      set T_X : ℝ := (X : ℝ) ^ θ
      set L : ℝ := Real.log (4 * (X : ℝ))
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have hT_pos : 0 < T_X := Real.rpow_pos_of_pos hX_pos θ
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
      have hL_ge1 : 1 ≤ L := by
        dsimp only [L]
        have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
        have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
        have h := Real.log_le_log (Real.exp_pos 1) hexp
        rwa [Real.log_exp] at h
      have hL5_le_L6 : L ^ 5 ≤ L ^ 6 := by
        calc L ^ 5 = L ^ 5 * 1 := (mul_one _).symm
          _ ≤ L ^ 5 * L := mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
          _ = L ^ 6 := by ring
      have h1_le_L6 : (1 : ℝ) ≤ L ^ 6 := one_le_pow₀ hL_ge1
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
      have h256UV : 256 * U_X * V_X ≤ X := by
        have hr : ((256 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast
          calc (256 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
              = (256 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
                mul_le_mul hX256 hUV_rpow (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
        exact Nat.cast_le.mp hr
      set T₀ : ℝ := (Real.pi / (24 * |(k₀ : ℝ)|)) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ))
      have hT₀_pos : 0 < T₀ := by dsimp only [T₀]; positivity
      let g_sq (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIMode U_X V_X
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode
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
      have hpt_core : ∀ t : ℝ, |t| ≤ T₀ →
          g_sq t ≤ C_opt ^ 2 * L ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
        intro t ht
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          calc |(k₀ : ℝ)| * |t| ≤ |(k₀ : ℝ)| * T₀ := mul_le_mul_of_nonneg_left ht hk0_pos.le
            _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
                dsimp only [T₀]; field_simp [hk0_pos.ne']; try ring
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hCopt ω (le_max_left 1 _) (le_max_left 1 _) h256UV hω_hi
        have hb' : ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
            C_opt * L ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
          refine hb.trans ?_
          calc C_opt * L ^ 3 * ((U_X * V_X : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
              ≤ C_opt * L ^ 3 * (X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hUV_rpow (by positivity))
                  (Real.rpow_nonneg hX_pos.le _)
            _ = C_opt * L ^ 3 * ((X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ))) := by ring
            _ = C_opt * L ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
                rw [← Real.rpow_add hX_pos]; ring_nf
        dsimp only [g_sq]; rw [hs_eq]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, show 3 * 2 = 6 from rfl,
          ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
        congr 2; push_cast; ring
      have htot_int :
          (∫ t in (-T_X)..T_X, g_sq t) ≤
            (2 * T_X) * (C_opt ^ 2 * L ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ)) +
              2 * C_MV * L ^ 6 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) +
              (864 / Real.pi) * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
        by_cases hT_le : T_X ≤ T₀
        · have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
            (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const
            (fun t ht => hpt_core t ((abs_le.mpr ht).trans hT_le))
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show T_X - (-T_X) = 2 * T_X by ring] at hm
          have hextra1 : 0 ≤ 2 * C_MV * L ^ 6 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
            positivity
          have hextra2 : 0 ≤ (864 / Real.pi) * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
            positivity
          linarith
        · have hT₀_lt : T₀ < T_X := not_le.mp hT_le
          have hm_core := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T₀ ≤ T₀)
            (hg_cont.intervalIntegrable (-T₀) T₀) intervalIntegrable_const
            (fun t ht => hpt_core t (abs_le.mpr ht))
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show T₀ - (-T₀) = 2 * T₀ by ring] at hm_core
          have hcore_le :
              (∫ t in (-T₀)..T₀, g_sq t) ≤
                (2 * T_X) * (C_opt ^ 2 * L ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ)) :=
            hm_core.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          let g_I (t : ℝ) : ℝ :=
            ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
          let g_sm (t : ℝ) : ℝ :=
            ‖CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
          have hgI_cont : Continuous g_I := by
            dsimp only [g_I]; simp_rw [hfun_s]
            exact ((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.norm).pow 2
          have hgsm_cont : Continuous g_sm := by
            dsimp only [g_sm]; simp_rw [hfun_s]
            exact ((continuous_dyadicSmoothMode_line hσ1 hω_c hX1).norm).pow 2
          have hpt_split : ∀ t : ℝ, g_sq t ≤ 2 * g_I t + 2 * g_sm t := fun t => by
            dsimp only [g_sq, g_I, g_sm]
            have htri := norm_sub_le
              (jetClearedDyadicTypeIMode U_X V_X
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X)
              (CriticalBorn.dyadicSmoothMode
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            have h2 : 0 ≤
              (‖jetClearedDyadicTypeIMode U_X V_X
                  (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ -
                ‖CriticalBorn.dyadicSmoothMode
                  (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖) ^ 2 :=
              sq_nonneg _
            linarith
          have hpow_1m2σ_sq : ((X : ℝ) ^ (1 - 2 * σ)) ^ 2 = (X : ℝ) ^ (2 - 4 * σ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hX_pos.le]
            congr 1; push_cast; ring
          have hsm_pt : ∀ {t : ℝ}, T₀ ≤ |t| →
              g_sm t ≤ (9 * (X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * (t ^ 2)⁻¹ := by
            intro t ht_abs
            set ω : ℝ := -((k₀ : ℝ) * t)
            have hω_abs : |ω| = |(k₀ : ℝ)| * |t| := by dsimp only [ω]; rw [abs_neg, abs_mul]
            have hω_pos : 0 < |ω| := by
              rw [hω_abs]; exact mul_pos hk0_pos (lt_of_lt_of_le hT₀_pos ht_abs)
            have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
                (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
              dsimp only [ω]; push_cast; ring
            set s_ω : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
            have hden_ge : |ω| ≤ ‖(1 : ℂ) - s_ω‖ := by
              have h := Complex.abs_im_le_norm ((1 : ℂ) - s_ω)
              have him : ((1 : ℂ) - s_ω).im = -ω := by simp [s_ω]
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
          linarith only [hcore_le, hwing_l, hwing_r, hsm_l, hsm_r, hI_wings, hT₀_inv,
            hs_adj1, hs_adj2, h36_eq]
      have hr1 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            (X : ℝ) ^ (2 * (u + v) - 4 * σ) ≤
          1 / (X : ℝ) ^ δ₂ := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
        have hle : δ₂ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        dsimp only [δ₁] at hle; linarith
      have hr2 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ) ≤
          1 / (X : ℝ) ^ δ₂ := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]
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
        rw [hcomb, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
        have hle : δ₂ ≤ θ - 2 * α := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hr4 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            ((X : ℝ) ^ (1 - 4 * σ + (u + v)) / T_X) ≤
          1 / (X : ℝ) ^ δ₂ := by
        dsimp only [T_X]
        rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
        have hle : δ₂ ≤ 1 - 2 * α + θ - (u + v) := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hms_div :
          jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X ≤
            C_opt ^ 2 * L ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) +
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
      have hm1 := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ C_opt ^ 2 * L ^ 6)
      have hm2 := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ C_MV * L ^ 6)
      have hm3 := mul_le_mul_of_nonneg_left hr3 (by positivity : 0 ≤ C_MV * L ^ 6)
      have hm4 := mul_le_mul_of_nonneg_left hr4 (by positivity : 0 ≤ (432 / Real.pi) * L ^ 6)
      have hlhs_rew :
          (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            (C_opt ^ 2 * L ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) +
              C_MV * L ^ 6 * (X : ℝ) ^ (1 - 4 * σ) +
              C_MV * L ^ 6 * ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) / T_X) +
              (432 / Real.pi) * L ^ 6 * ((X : ℝ) ^ (1 - 4 * σ + (u + v)) / T_X)) =
          (C_opt ^ 2 * L ^ 6) *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 * (u + v) - 4 * σ)) +
            (C_MV * L ^ 6) * ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ)) +
            (C_MV * L ^ 6) *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) / T_X)) +
            ((432 / Real.pi) * L ^ 6) *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * ((X : ℝ) ^ (1 - 4 * σ + (u + v)) / T_X)) := by
        ring
      rw [hlhs_rew]
      have hrew_r :
          C_tot * (L ^ 6 / (X : ℝ) ^ δ₂) =
          (C_opt ^ 2 * L ^ 6) * (1 / (X : ℝ) ^ δ₂) +
            (C_MV * L ^ 6) * (1 / (X : ℝ) ^ δ₂) +
            (C_MV * L ^ 6) * (1 / (X : ℝ) ^ δ₂) +
            ((432 / Real.pi) * L ^ 6) * (1 / (X : ℝ) ^ δ₂) := by
        dsimp only [C_tot]; ring
      dsimp only [L] at hm1 hm2 hm3 hm4 hrew_r ⊢
      rw [hrew_r]
      linarith

/-- Uniform over-height pointwise-squared Type-I majorant on `[-(X^θ + 1), X^θ + 1]` across the
entire optimal cone `u + v < 1 - α`, `0 ≤ θ < 1 - (u + v)`. -/
private lemma eventually_overHeight_band_typeI_sq_le
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (_hα1 : α < 1)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α)
    (_hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v)) :
    ∀ᶠ X : ℕ in atTop,
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      U_X < X ∧
      ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
        jetClearedTypeIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤
          (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
  obtain ⟨C_opt, hCopt_pos, hCopt⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal hσ0 hσ1
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set δ : ℝ := 2 * ((1 - α) - (u + v))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hu_lt1 : u < 1 := by linarith
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto
      (fun X : ℕ => C_opt ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < δ / 6)).tendsto_div_nhds_zero.comp
      h4).pow 6).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 6 ≠ 0), mul_zero] at h1
    have h2 : Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 6)) 6,
        ← Real.rpow_mul (by positivity), show δ / 6 * (6 : ℕ) = δ by push_cast; ring,
        Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
    simpa only [mul_zero] using h2.const_mul (C_opt ^ 2)
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_256 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_T : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v) - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
      hlim_u.eventually_ge_atTop 2,
      hlim_256.eventually_ge_atTop 256,
      hlim_T.eventually_ge_atTop (48 * |(k₀ : ℝ)| / Real.pi),
      hmaj.eventually (Iic_mem_nhds zero_lt_one)]
    with X hX2 hXu2 hX256 hXT hmaj_le1
  set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
  set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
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
  have h256UV : 256 * U_X * V_X ≤ X := by
    have hr : ((256 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      calc (256 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
          = (256 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
            mul_le_mul hX256 hUV_rpow (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
    exact Nat.cast_le.mp hr
  have hT_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_ge1 _hθ0
  have hT_band :
      |(k₀ : ℝ)| * (2 * (X : ℝ) ^ θ) ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
    have h1 : (48 * |(k₀ : ℝ)| / Real.pi) * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
      calc (48 * |(k₀ : ℝ)| / Real.pi) * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ))
          ≤ (X : ℝ) ^ (1 - (u + v) - θ) * ((X : ℝ) ^ θ * (X : ℝ) ^ (u + v)) :=
            mul_le_mul hXT (mul_le_mul_of_nonneg_left hUV_rpow (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
              show 1 - (u + v) - θ + (θ + (u + v)) = 1 by ring, Real.rpow_one]
    have h2 := (div_le_iff₀ Real.pi_pos).mp (by
      calc (48 * |(k₀ : ℝ)| * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ))) / Real.pi
          = (48 * |(k₀ : ℝ)| / Real.pi) * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ)) := by ring
        _ ≤ (X : ℝ) := h1)
    calc |(k₀ : ℝ)| * (2 * (X : ℝ) ^ θ)
        ≤ ((Real.pi / 24) * (X : ℝ)) / ((U_X * V_X : ℕ) : ℝ) :=
          (le_div_iff₀ hUV_pos).mpr (by linarith)
      _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by ring
  refine ⟨hUX_lt, fun τ hτ => ?_⟩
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
  have hpt_t : ∀ t ∈ Set.Icc (τ - 1) (τ + 1),
      g_sq t ≤ (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
    intro t ht
    have ht_abs : |t| ≤ 2 * (X : ℝ) ^ θ := by
      rw [abs_le]
      exact ⟨by linarith [hτ.1, ht.1, hT_ge1], by linarith [hτ.2, ht.2, hT_ge1]⟩
    set ω : ℝ := -((k₀ : ℝ) * t)
    have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
      dsimp only [ω]; rw [abs_neg, abs_mul]
      exact (mul_le_mul_of_nonneg_left ht_abs hk0_pos.le).trans hT_band
    have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
        (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
      dsimp only [ω]; push_cast; ring
    have hb := hCopt ω (le_max_left 1 _) (le_max_left 1 _) h256UV hω_hi
    have hb' : ‖jetClearedDyadicTypeIMode U_X V_X
          (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
        C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
      refine hb.trans ?_
      calc C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * ((U_X * V_X : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
          ≤ C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hUV_rpow (by positivity))
              (Real.rpow_nonneg hX_pos.le _)
        _ = C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
              ((X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ))) := by ring
        _ = C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
            rw [← Real.rpow_add hX_pos]; ring_nf
    dsimp only [g_sq]; rw [hs_eq]
    have hsq_bd :
        ‖jetClearedDyadicTypeIMode U_X V_X (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ^ 2 ≤
          C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ _),
        ← Real.rpow_mul hX_pos.le]
      congr 1; congr 1; push_cast; ring
    have hsplit_rpow :
        (X : ℝ) ^ (2 * (u + v) - 4 * σ) =
          (1 / (X : ℝ) ^ δ) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
      rw [one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]
      congr 1; dsimp only [δ]; ring
    refine hsq_bd.trans ?_
    rw [hsplit_rpow]
    calc C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
            ((1 / (X : ℝ) ^ δ) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)))
        = (C_opt ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ)) *
            (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by ring
      _ ≤ 1 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
          mul_le_mul_of_nonneg_right hmaj_le1 (Real.rpow_nonneg hX_pos.le _)
      _ = (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := one_mul _
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : τ - 1 ≤ τ + 1)
    (hg_cont.intervalIntegrable (τ - 1) (τ + 1)) intervalIntegrable_const hpt_t
  rw [intervalIntegral.integral_const, smul_eq_mul, show (τ + 1) - (τ - 1) = 2 by ring] at hm
  unfold jetClearedTypeIShiftedUnitMeanSq
  dsimp only [g_sq] at hm
  linarith

/-- **Uniform sliding unit-window `[τ(X) - 1, τ(X) + 1]` over-height Type-I vanishing across the
entire optimal cone `u + v < 1 - α`, `0 ≤ θ < 1 - (u + v)` (`0 < σ < 1 / 2`, `0 ≤ α < 1`):**
along **any** window-center trajectory `|τ(X)| ≤ X^θ`, normalized sliding unit-window Type-I mean
square converges to `0`. -/
theorem zetaFree_slidingUnitWindow_typeI_tendsto_zero_optimal
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v))
    (τ : ℕ → ℝ) (hτ : ∀ᶠ X : ℕ in atTop, |τ X| ≤ (X : ℝ) ^ θ) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIShiftedUnitMeanSq σ k₀ U_X V_X X (τ X))
      atTop (𝓝 0) := by
  set η : ℝ := min ((1 - α - (u + v)) / 2) ((1 - α) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  set α' : ℝ := α + η
  have hα'0 : 0 ≤ α' := by dsimp only [α']; linarith
  have hα'1 : α' < 1 := by
    have : η ≤ (1 - α) / 2 := min_le_right _ _
    dsimp only [α']; linarith
  have huv' : u + v < 1 - α' := by
    have : η ≤ (1 - α - (u + v)) / 2 := min_le_left _ _
    dsimp only [α']; linarith
  have hev := eventually_overHeight_band_typeI_sq_le
    hσ0 hσ1 hk₀ hα'0 hα'1 hu0 hv0 huv' hθ0 hθ_hi
  have hmaj : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(2 * η))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with X _
    unfold jetClearedTypeIShiftedUnitMeanSq
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      (mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
  · filter_upwards [eventually_ge_atTop 1, hev, hτ] with X hX1 hbd hτX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hτ_mem : τ X ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) := abs_le.mp hτX
    have hle := hbd.2 (τ X) hτ_mem
    calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
          jetClearedTypeIShiftedUnitMeanSq σ k₀
            (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) X (τ X)
        ≤ (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 * (1 - 2 * σ - α')) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hX_pos.le _)
      _ = (X : ℝ) ^ (-(2 * η)) := by
          rw [← Real.rpow_add hX_pos]; congr 1; dsimp only [α']; ring

/-- **Uniform over-height sliding unit-window `[τ - 1, τ + 1]` full-mode `↔` Type-II equivalence
across the optimal Dirichlet-hyperbola cone `u + v < 1 - α`, `0 ≤ θ < 1 - (u + v)`
(`0 < σ < 1 / 2`, `0 ≤ α < 1`, `k₀ ≠ 0`):**
uniform `O(X^{2(1 - 2σ - α)})` decay across `|τ| ≤ X^θ` of `jetClearedTypeIIShiftedUnitMeanSq` is
unconditionally equivalent (`↔`) to uniform `O(X^{2(1 - 2σ - α)})` decay across `|τ| ≤ X^θ` of the
sieve-free full mode `fullDyadicVonMangoldtShiftedUnitMeanSq`. -/
theorem slidingUnitWindow_fullDyadicVonMangoldt_iff_typeII_optimal
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v)) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
        let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
        let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
        jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤
          K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ↔
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
        fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ ≤
          K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 2).and
      (eventually_overHeight_band_typeI_sq_le hσ0 hσ1 hk₀ hα0 hα1 hu0 hv0 huv hθ0 hθ_hi))
  have hlarge : ∀ X : ℕ, X₁ ≤ X →
      ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
        let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
        let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
        jetClearedTypeIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤
          (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ∧
        fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ ≤
          2 * jetClearedTypeIShiftedUnitMeanSq σ k₀ U_X V_X X τ +
            2 * jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ ∧
        jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤
          2 * fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ +
            2 * jetClearedTypeIShiftedUnitMeanSq σ k₀ U_X V_X X τ := by
    intro X hge τ hτ U_X V_X
    obtain ⟨hX2, hUX_lt, hI_all⟩ := hX₁ X hge
    have hX1 : 1 ≤ X := by omega
    have hI_bd := hI_all τ hτ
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
      ‖jetClearedDyadicTypeIMode U_X V_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_II (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X V_X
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
    have hpt1 : ∀ t ∈ Set.Icc (τ - 1) (τ + 1), f_vm t ≤ 2 * f_I t + 2 * f_II t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X s_t
      have hid : CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X =
          (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) +
            jetClearedDyadicTypeIIMode U_X V_X s_t X := by rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 ≤
        2 * ‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIIMode U_X V_X s_t X‖ ^ 2
      rw [hid]
      have htri := norm_add_le
        (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIIMode U_X V_X s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIIMode U_X V_X s_t X‖) ^ 2 := sq_nonneg _
      linarith
    have hpt2 : ∀ t ∈ Set.Icc (τ - 1) (τ + 1), f_II t ≤ 2 * f_vm t + 2 * f_I t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X s_t
      have hid : jetClearedDyadicTypeIIMode U_X V_X s_t X =
          (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X) -
            (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) := by
        rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖jetClearedDyadicTypeIIMode U_X V_X s_t X‖ ^ 2 ≤
        2 * ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2
      rw [hid]
      have htri := norm_sub_le
        (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖) ^ 2 :=
        sq_nonneg _
      linarith
    have hi1 : IntervalIntegrable (fun t : ℝ => 2 * f_I t + 2 * f_II t)
        volume (τ - 1) (τ + 1) :=
      ((hc_I.const_mul 2).add (hc_II.const_mul 2)).intervalIntegrable _ _
    have hm1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : τ - 1 ≤ τ + 1)
      (hc_vm.intervalIntegrable _ _) hi1 hpt1
    rw [intervalIntegral.integral_add ((hc_I.const_mul 2).intervalIntegrable _ _)
        ((hc_II.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm1
    have hi2 : IntervalIntegrable (fun t : ℝ => 2 * f_vm t + 2 * f_I t)
        volume (τ - 1) (τ + 1) :=
      ((hc_vm.const_mul 2).add (hc_I.const_mul 2)).intervalIntegrable _ _
    have hm2 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : τ - 1 ≤ τ + 1)
      (hc_II.intervalIntegrable _ _) hi2 hpt2
    rw [intervalIntegral.integral_add ((hc_vm.const_mul 2).intervalIntegrable _ _)
        ((hc_I.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm2
    refine ⟨hI_bd, ?_, ?_⟩
    · unfold fullDyadicVonMangoldtShiftedUnitMeanSq jetClearedTypeIShiftedUnitMeanSq
        jetClearedTypeIIShiftedUnitMeanSq
      have hmul := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp only [f_vm, f_I, f_II] at hmul; linarith
    · unfold fullDyadicVonMangoldtShiftedUnitMeanSq jetClearedTypeIShiftedUnitMeanSq
        jetClearedTypeIIShiftedUnitMeanSq
      have hmul := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp only [f_vm, f_I, f_II] at hmul; linarith
  -- Height-independent finite-prefix (`2 ≤ X < X₁`) uniform bounds for both `f_vm` and `f_II`:
  have hprefix_vm_pt : ∀ (X : ℕ), 2 ≤ X → ∀ (t : ℝ),
      ‖CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
        (∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) +
          (X : ℝ) ^ (1 - 2 * σ) := by
    intro X hX2 t
    set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
    have hs_re : s_t.re = 2 * σ := by simp [s_t]
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hvm_le :
        ‖CriticalBorn.dyadicVonMangoldtMode s_t X‖ ≤
          ∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ) := by
      unfold CriticalBorn.dyadicVonMangoldtMode
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.neg_re, hs_re]
      have hr : (n : ℝ) ^ (-(2 * σ)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)).trans_eq
          (Real.rpow_zero _)
      linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n),
        mul_le_mul_of_nonneg_left hr (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
    have hsm_le : ‖CriticalBorn.dyadicSmoothMode s_t X‖ ≤ (X : ℝ) ^ (1 - 2 * σ) := by
      have hs_ne1 : s_t ≠ 1 := fun h => by
        have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
      have h1s_ne : (1 : ℂ) - s_t ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
      have hcont : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-s_t)) volume (X : ℝ) (2 * (X : ℝ)) :=
        (((continuousOn_ofReal_cpow_Ici_pos_opt (-s_t) hX_pos).mono
          Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith))
      have hd : ∀ y ∈ Set.uIcc (X : ℝ) (2 * (X : ℝ)),
          HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s_t) / (1 - s_t)) ((y : ℂ) ^ (-s_t)) y := by
        intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
        have hy0 : 0 < y := lt_of_lt_of_le hX_pos hy.1
        exact ((hasDerivAt_ofReal_cpow_const_pos_opt (c := 1 - s_t) hy0).div_const (1 - s_t)).congr_deriv
          (by rw [show (1 : ℂ) - s_t - 1 = -s_t by ring, mul_div_cancel_left₀ _ h1s_ne])
      have hint_eq : (∫ y in (X : ℝ)..(2 * (X : ℝ)), (y : ℂ) ^ (-s_t)) =
          CriticalBorn.dyadicSmoothMode s_t X := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont,
          ofReal_mul_cpow_opt zero_lt_two hX_pos (1 - s_t)]
        simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast, CriticalBorn.dyadicSmoothMode]
        field_simp [h1s_ne]; try ring
      rw [← hint_eq]
      have hm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (X : ℝ)) (b := 2 * (X : ℝ)) (f := fun y : ℝ => (y : ℂ) ^ (-s_t))
        (C := (X : ℝ) ^ (-(2 * σ))) fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy
          have hy0 : 0 < y := lt_of_lt_of_le hX_pos hy.1.le
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re, hs_re]
          exact Real.rpow_le_rpow_of_nonpos hX_pos hy.1.le (by linarith)
      rw [abs_of_nonneg (by linarith), show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring] at hm
      refine hm.trans_eq ?_
      rw [show (1 : ℝ) - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
    exact (norm_sub_le _ _).trans (add_le_add hvm_le hsm_le)
  have hprefix_II_pt : ∀ (X U V : ℕ), 2 ≤ X → ∀ (t : ℝ),
      ‖jetClearedDyadicTypeIIMode U V
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
        ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U V n| := by
    intro X U V hX2 t
    have hX1 : 1 ≤ X := by omega
    unfold jetClearedDyadicTypeIIMode jetClearedTypeIICoeff
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      show (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)).re = -(2 * σ) by simp]
    have hr : (n : ℝ) ^ (-(2 * σ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)).trans_eq
        (Real.rpow_zero _)
    exact mul_le_of_le_one_right (abs_nonneg _) hr
  constructor
  · rintro ⟨K₂, hK₂_pos, hK₂⟩
    let pad_vm (k : ℕ) : ℝ :=
      (((∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ)) +
          (k : ℝ) ^ (1 - 2 * σ)) ^ 2) *
        (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
    have hpad_nn : ∀ k : ℕ, 0 ≤ pad_vm k := fun k =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    set K_vm : ℝ := 2 * K₂ + 3 + ∑ k ∈ Finset.range X₁, pad_vm k
    refine ⟨K_vm, by
        dsimp only [K_vm]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun X hX2 τ hτ => ?_⟩
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
    by_cases hge : X₁ ≤ X
    · obtain ⟨hI_bd, hvm_le, _⟩ := hlarge X hge τ hτ
      have hII_bd := hK₂ X hX2 τ hτ
      have hK_ge : 2 + 2 * K₂ ≤ K_vm := by dsimp only [K_vm]; linarith
      calc fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ
          ≤ (2 + 2 * K₂) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by linarith
        _ ≤ K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
        Finset.single_le_sum (f := pad_vm) (fun k _ => hpad_nn k) hmem
      set B_X : ℝ := (∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) +
        (X : ℝ) ^ (1 - 2 * σ)
      let g_vm (t : ℝ) : ℝ :=
        ‖CriticalBorn.dyadicVonMangoldtMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      have hg_cont : Continuous g_vm := by
        dsimp only [g_vm]
        have hfun : ∀ t : ℝ,
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          intro t; push_cast; ring
        simp_rw [hfun]
        have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
          (continuous_const.mul continuous_id).neg
        exact (((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_c).1.sub
          (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : τ - 1 ≤ τ + 1)
        (hg_cont.intervalIntegrable (τ - 1) (τ + 1)) intervalIntegrable_const
        (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hprefix_vm_pt X hX2 t) 2)
      rw [intervalIntegral.integral_const, smul_eq_mul, show (τ + 1) - (τ - 1) = 2 by ring] at hm
      have hms_le : fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ ≤ B_X ^ 2 := by
        unfold fullDyadicVonMangoldtShiftedUnitMeanSq
        dsimp only [g_vm] at hm
        linarith
      have hscale : B_X ^ 2 = pad_vm X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_vm, B_X]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_vm X ≤ K_vm := by dsimp only [K_vm]; linarith
      exact (hms_le.trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  · rintro ⟨K_vm, hKvm_pos, hKvm⟩
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
      let V_k := max 1 ⌊(k : ℝ) ^ v⌋₊
      ((∑ n ∈ Finset.Ico k (2 * k), |jetClearedTypeIICoeff U_k V_k n|) ^ 2) *
        (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
    have hpad_nn : ∀ k : ℕ, 0 ≤ pad_II k := fun k =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    set K₂ : ℝ := 2 * K_vm + 3 + ∑ k ∈ Finset.range X₁, pad_II k
    refine ⟨K₂, by
        dsimp only [K₂]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun X hX2 τ hτ => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
    by_cases hge : X₁ ≤ X
    · obtain ⟨hI_bd, _, hII_le⟩ := hlarge X hge τ hτ
      have hvm_bd := hKvm X hX2 τ hτ
      have hK_ge : 2 * K_vm + 2 ≤ K₂ := by dsimp only [K₂]; linarith
      calc jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ
          ≤ (2 * K_vm + 2) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by linarith
        _ ≤ K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
        Finset.single_le_sum (f := pad_II) (fun k _ => hpad_nn k) hmem
      set B_II : ℝ := ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n|
      let g_II (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIIMode U_X V_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      have hg_cont : Continuous g_II := by
        dsimp only [g_II]
        have hfun : ∀ t : ℝ,
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          intro t; push_cast; ring
        simp_rw [hfun]
        have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
          (continuous_const.mul continuous_id).neg
        exact ((continuous_jetClearedMode_pieces hX1 σ hω_c).2.2.norm).pow 2
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : τ - 1 ≤ τ + 1)
        (hg_cont.intervalIntegrable (τ - 1) (τ + 1)) intervalIntegrable_const
        (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hprefix_II_pt X U_X V_X hX2 t) 2)
      rw [intervalIntegral.integral_const, smul_eq_mul, show (τ + 1) - (τ - 1) = 2 by ring] at hm
      have hms_le : jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤ B_II ^ 2 := by
        unfold jetClearedTypeIIShiftedUnitMeanSq
        dsimp only [g_II] at hm
        linarith
      have hscale : B_II ^ 2 = pad_II X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_II, B_II, U_X, V_X]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_II X ≤ K₂ := by dsimp only [K₂]; linarith
      exact (hms_le.trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))

/-- **Elimination of the `θ / 2` growing-clock dilution law via sliding unit windows
(`0 < σ < 1 / 2`, `0 < α < 1 / 2`, `u + v < 1 - α`, `0 ≤ θ < 1 - (u + v)`, `k₀ ≠ 0`):**
whereas the diluted average `(2 X^θ)⁻¹ ∫_{-X^θ}^{X^θ}` degrades zero-free forcing to
`zeroReSup ≤ 1 - (α - θ / 2)` (losing all zero sensitivity at `θ = 2α`), uniform sliding unit-window
decay across `τ ∈ [-X^θ, X^θ]` of **either** `jetClearedTypeIIShiftedUnitMeanSq` **or** the
sieve-free full mode `fullDyadicVonMangoldtShiftedUnitMeanSq` unconditionally forces
`zeroReSup ≤ 1 - α` with **zero** `θ / 2` loss (including across `2α ≤ θ < 1 - (u + v)`). -/
theorem zeroReSup_le_of_slidingUnitWindow_full_or_typeII
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v))
    (hslide :
      (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
        ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
          jetClearedTypeIIShiftedUnitMeanSq σ k₀
            (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) X τ ≤
            K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ∨
      (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
        ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
          fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ ≤
            K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α)))) :
    _root_.RHTower.zeroReSup ≤ 1 - α := by
  have hII_ex :
      ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
        ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
          jetClearedTypeIIShiftedUnitMeanSq σ k₀
            (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) X τ ≤
            K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
    rcases hslide with h1 | h2
    · exact h1
    · exact (slidingUnitWindow_fullDyadicVonMangoldt_iff_typeII_optimal
        hσ0 hσ1 hk₀ hα0.le (by linarith) hu0 hv0 huv hθ0 hθ_hi).mpr h2
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := hII_ex
  refine zeroReSup_le_of_unitWindow_L2_typeII
    hσ0 hσ1 hk₀ hα0 hα_half hu0 hv0 huv (by positivity : 0 < 2 * K₂) fun X hX2 => ?_
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) :=
    ⟨by linarith, by linarith⟩
  have h0 := hK₂ X hX2 0 h0_mem
  unfold jetClearedTypeIIShiftedUnitMeanSq at h0
  rw [zero_sub, zero_add] at h0
  linarith

/-! ### Part 4: Full Critical-Line Triangle `u + v < 1 / 2` Universal-Cutoff Equivalence and All-Strip `IsRuler` -/

private lemma fullMode_iff_typeII_asymmetric_of_typeI_vanishing
    {σ α θ u v : ℝ} (hσ1 : σ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1) (_hθ0 : 0 ≤ θ) (k₀ : ℤ)
    (hI_zero : Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ))
      atTop (𝓝 0)) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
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
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
        (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ∧
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        2 * jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) +
          2 * jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ∧
      jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
        2 * fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) +
          2 * jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) := by
    intro X hge U_X V_X
    obtain ⟨⟨hX2, hXu2⟩, hI_le1⟩ := hX₁ X hge
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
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
    have hI_bd : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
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
      ‖jetClearedDyadicTypeIMode U_X V_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_II (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X V_X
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
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X s_t
      have hid : CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X =
          (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) +
            jetClearedDyadicTypeIIMode U_X V_X s_t X := by rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 ≤
        2 * ‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIIMode U_X V_X s_t X‖ ^ 2
      rw [hid]
      have htri := norm_add_le
        (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIIMode U_X V_X s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIIMode U_X V_X s_t X‖) ^ 2 := sq_nonneg _
      linarith
    have hpt2 : ∀ t ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ), f_II t ≤ 2 * f_vm t + 2 * f_I t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X s_t
      have hid : jetClearedDyadicTypeIIMode U_X V_X s_t X =
          (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X) -
            (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) := by
        rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖jetClearedDyadicTypeIIMode U_X V_X s_t X‖ ^ 2 ≤
        2 * ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2
      rw [hid]
      have htri := norm_sub_le
        (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIMode U_X V_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖) ^ 2 :=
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
      let V_k := max 1 ⌊(k : ℝ) ^ v⌋₊
      |jetClearedGrowingClockMeanSq σ k₀ U_k V_k k ((k : ℝ) ^ θ)| *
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
      calc jetClearedGrowingClockMeanSq σ k₀ (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊)
              X ((X : ℝ) ^ θ)
          ≤ (2 * K_vm + 2) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by linarith
        _ ≤ K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
        Finset.single_le_sum (f := pad_II)
          (fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmem
      have hscale : |jetClearedGrowingClockMeanSq σ k₀
            (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) X ((X : ℝ) ^ θ)| =
          pad_II X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_II]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_II X ≤ K₂ := by dsimp only [K₂]; linarith
      exact ((le_abs_self _).trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))

/-- **Full critical-line triangle (`u > 0, v > 0, u + v < 1 / 2`) universal-cutoff growing-clock
full-mode `↔` Type-II equivalence across ALL `0 ≤ α ≤ 1 / 2` (including `α = 1 / 2`!) and ALL
`0 ≤ θ < 1 - (u + v)` (`0 < σ < 1 / 2`, `k₀ ≠ 0`):**
upgrades `fixedNinthCutoff_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII` from `u = v = 1 / 9`
(`u + v < 1 / 4`) to **every** fixed cutoff pair in the optimal critical-line triangle
`u + v < 1 / 2` (e.g. symmetric `u = v = 1 / 5` across `0 ≤ θ < 3 / 5`). -/
theorem optimalTriangle_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (_hα0 : 0 ≤ α) (hα_le_half : α ≤ 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v)) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ↔
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  obtain ⟨C_opt, hCopt_pos, hCopt⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal hσ0 hσ1
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set δ : ℝ := 2 * (1 / 2 - (u + v))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto
      (fun X : ℕ => C_opt ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < δ / 6)).tendsto_div_nhds_zero.comp
      h4).pow 6).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 6 ≠ 0), mul_zero] at h1
    have h2 : Tendsto
        (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 6)) 6,
        ← Real.rpow_mul (by positivity), show δ / 6 * (6 : ℕ) = δ by push_cast; ring,
        Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
    simpa only [mul_zero] using h2.const_mul (C_opt ^ 2)
  have hlim_256 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_T : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v) - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hI_zero : Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2] with X _
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
      unfold jetClearedTypeIGrowingClockMeanSq
      exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2, hlim_256.eventually_ge_atTop 256,
          hlim_T.eventually_ge_atTop (24 * |(k₀ : ℝ)| / Real.pi)]
        with X hX2 hX256 hXT
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      set T_X : ℝ := (X : ℝ) ^ θ
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have hT_pos : 0 < T_X := Real.rpow_pos_of_pos hX_pos θ
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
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
      have h256UV : 256 * U_X * V_X ≤ X := by
        have hr : ((256 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast
          calc (256 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
              = (256 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
                mul_le_mul hX256 hUV_rpow (Nat.cast_nonneg _) (by positivity)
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
          g_sq t ≤ C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
        intro t ht
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hk0_pos.le).trans hT_band
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hCopt ω (le_max_left 1 _) (le_max_left 1 _) h256UV hω_hi
        have hb' : ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
            C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
          refine hb.trans ?_
          calc C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * ((U_X * V_X : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
              ≤ C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hUV_rpow (by positivity))
                  (Real.rpow_nonneg hX_pos.le _)
            _ = C_opt * (Real.log (4 * (X : ℝ))) ^ 3 *
                  ((X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ))) := by ring
            _ = C_opt * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ ((u + v) - 2 * σ) := by
                rw [← Real.rpow_add hX_pos]; ring_nf
        dsimp only [g_sq]; rw [hs_eq]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ _),
          ← Real.rpow_mul hX_pos.le]
        congr 1; congr 1; push_cast; ring
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
        (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const hpt_t
      rw [intervalIntegral.integral_const, smul_eq_mul, show T_X - (-T_X) = 2 * T_X by ring] at hm
      have hms_le : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X ≤
          C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
        unfold jetClearedTypeIGrowingClockMeanSq
        calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t
            ≤ (1 / (2 * T_X)) *
                ((2 * T_X) * (C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
                  (X : ℝ) ^ (2 * (u + v) - 4 * σ))) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ) := by
              field_simp [hT_pos.ne']
      have hexp_le :
          (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 * (u + v) - 4 * σ) ≤
            1 / (X : ℝ) ^ δ := by
        rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ _), ← Real.rpow_neg hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; linarith)
      calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X
          ≤ (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
              (C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (2 * (u + v) - 4 * σ)) :=
            mul_le_mul_of_nonneg_left hms_le (Real.rpow_nonneg hX_pos.le _)
        _ = C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 * (u + v) - 4 * σ)) := by ring
        _ ≤ C_opt ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (1 / (X : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = C_opt ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ) := by ring
  exact fullMode_iff_typeII_asymmetric_of_typeI_vanishing hσ1 hu0 (by linarith) hθ0 k₀ hI_zero

/-- Polylogarithmic growing-clock pure Type-II reading at **any fixed universal `α`-independent
cutoff pair** `(u, v)` (`U_X = max 1 ⌊X^u⌋₊`, `V_X = max 1 ⌊X^v⌋₊`) in the critical-line
Dirichlet-hyperbola triangle `u > 0, v > 0, u + v < 1 / 2`. -/
def OptimalTrianglePolylogTypeIIReading (u v σ A : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((Real.log (4 * (X : ℝ))) ^ A) ≤
        K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))

/-- **Full critical-line triangle (`∀ u > 0, v > 0, u + v < 1 / 2`) universal-cutoff all-strip
polylogarithmic `IsRuler` (`0 < σ < 1 / 2`, `A ≥ 0`, `k₀ ≠ 0`):**
every fixed universal cutoff pair `(U_X, V_X) = (max 1 ⌊X^u⌋₊, max 1 ⌊X^v⌋₊)` with `u + v < 1 / 2`
forms an exact `IsRuler` for `zetaZeroWidth` across the entire half-open critical strip `[0, 1 / 2)`. -/
theorem isRuler_optimalTriangle_polylogGrowingClockL2TypeIIReading
    {u v σ A : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hA0 : 0 ≤ A)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (OptimalTrianglePolylogTypeIIReading u v σ A k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hu_lt1 : u < 1 := by linarith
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
    have huv' : u + v < 1 - α' := by linarith
    obtain ⟨K_I, hKI_pos, hKI⟩ :=
      unconditional_jetClearedModeTypeI_power_bound
        hσ0 hσ1 hu0 hv0 hα'0 hα'_half huv'
    obtain ⟨K_vm, hKvm_pos, hKvm⟩ :=
      dyadicVonMangoldtMode_bound_of_zeroReSup_lt hσ0 hσ1 hα'0 hα'_half (by linarith)
    obtain ⟨B_log, hBlog_pos, hBlog⟩ := exists_polylog_div_rpow_bound A hδ_pos
    have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
      let V_k := max 1 ⌊(k : ℝ) ^ v⌋₊
      (∑ n ∈ Finset.Ico k (2 * k), |jetClearedTypeIICoeff U_k V_k n|) *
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
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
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
        ‖jetClearedDyadicTypeIIMode U_X V_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
        M_amp * (X : ℝ) ^ (1 - 2 * σ - α) := by
      intro t ht_m
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
      by_cases hge : X₁ ≤ X
      · obtain ⟨_, hXu2⟩ := hX₁ X hge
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
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        rw [hs_eq]
        set s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X s
        have heq_II : jetClearedDyadicTypeIIMode U_X V_X s X =
            (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
              (jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X) := by
          rw [hdecomp]; ring
        rw [heq_II]
        have htri := norm_sub_le
          (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X)
          (jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X)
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
                (jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X)‖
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
            ‖jetClearedDyadicTypeIIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
            (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n|) *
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
        calc ‖jetClearedDyadicTypeIIMode U_X V_X
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖
            ≤ pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
              refine htriv.trans ?_
              have hsum_abs_nn :
                  0 ≤ ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              calc (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n|) *
                      (X : ℝ) ^ (-(2 * σ))
                  ≤ (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n|) *
                      ((X : ℝ) ^ (2 * σ + α - 1) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
                    mul_le_mul_of_nonneg_left hscale_le hsum_abs_nn
                _ = pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
                    dsimp only [pad_II, U_X, V_X]; ring
          _ ≤ M_amp * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hX_pos.le _)
    let g_sq (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X V_X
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
  · -- Reverse (`OptimalTrianglePolylogTypeIIReading u v σ A k₀ β ⇒ zeroReSup ≤ 1 / 2 + β`):
    intro hread
    by_contra hgt
    replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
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
    set η : ℝ := min (α / 2) (min δ ((1 / 2 - β) / 2) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hα0)
      (half_pos (lt_min hδ_pos (by linarith)))
    set α_eff : ℝ := α - η
    have hα_eff0 : 0 < α_eff := by
      have : η ≤ α / 2 := min_le_left _ _
      dsimp only [α_eff]; linarith
    have hα_eff_half : α_eff < 1 / 2 := by dsimp only [α_eff]; linarith
    have huv_eff : u + v < 1 - α_eff := by linarith
    obtain ⟨B_log, hBlog_pos, hBlog⟩ := exists_polylog_div_rpow_bound A (by positivity : 0 < 2 * η)
    have hunit_le : _root_.RHTower.zeroReSup ≤ 1 - α_eff := by
      refine zeroReSup_le_of_unitWindow_L2_typeII
        hσ0 hσ1 hk₀ hα_eff0 hα_eff_half hu0 hv0
        huv_eff (show 0 < 2 * K * B_log by positivity) fun X hX2 => ?_
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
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
        ‖jetClearedDyadicTypeIIMode U_X V_X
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

/-- **Full critical-line triangle (`∀ u > 0, v > 0, u + v < 1 / 2`) universal-cutoff polylogarithmic
`RiemannHypothesis` equivalence (`0 < σ < 1 / 2`, `A ≥ 0`, `k₀ ≠ 0`):**
for **every** fixed cutoff pair `(U_X, V_X) = (max 1 ⌊X^u⌋₊, max 1 ⌊X^v⌋₊)` in `u + v < 1 / 2`
(including symmetric `u = v = 1 / 5`), `RiemannHypothesis` is unconditionally equivalent to
`OptimalTrianglePolylogTypeIIReading u v σ A k₀ 0`. -/
theorem rh_iff_optimalTriangle_polylogGrowingClockL2TypeII
    {u v σ A : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hA0 : 0 ≤ A)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔ OptimalTrianglePolylogTypeIIReading u v σ A k₀ 0 := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
  have hr := isRuler_optimalTriangle_polylogGrowingClockL2TypeIIReading
    hu0 hv0 huv hσ0 hσ1 hA0 hk₀ 0 ⟨le_rfl, by norm_num⟩
  constructor
  · intro h0
    exact hr.mp (le_of_eq h0)
  · intro hread
    exact le_antisymm (hr.mpr hread) GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg

#print axioms norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_coupledEM
#print axioms norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal
#print axioms zetaFree_uniform_overHeight_typeI_tendsto_zero_optimal
#print axioms zetaFree_uniform_overHeight_typeI_superSqrt_optimalTriangle
#print axioms zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero_optimal
#print axioms zetaFree_slidingUnitWindow_typeI_tendsto_zero_optimal
#print axioms slidingUnitWindow_fullDyadicVonMangoldt_iff_typeII_optimal
#print axioms zeroReSup_le_of_slidingUnitWindow_full_or_typeII
#print axioms optimalTriangle_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII
#print axioms isRuler_optimalTriangle_polylogGrowingClockL2TypeIIReading
#print axioms rh_iff_optimalTriangle_polylogGrowingClockL2TypeII

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
