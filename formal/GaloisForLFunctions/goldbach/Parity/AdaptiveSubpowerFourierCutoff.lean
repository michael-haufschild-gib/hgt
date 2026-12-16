import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic

/-!
# Prescribed Subpower Cutoff Falsification and Adaptive Diagonal Subpower Fourier Cutoff

This module resolves the smooth-periodic Fourier cutoff audit for `X^{o(1)}`-regular periodic
weights:

1. **Prescribed subpower Fourier cutoff falsification**
   (`prescribed_subpower_cutoff_counterexample`):
   for *every* prescribed integer cutoff sequence `K : ℕ → ℕ` with
   `log(K(X) + 1) / log X → 0`, the `1`-periodic `C^∞` cosine family
   `Ψ_X(y) = cos(2π (K(X) + 1) y)` satisfies fixed-order subpower derivative bounds
   `‖D^j Ψ_X(y)‖ ≤ (2π (K(X) + 1))^j` (`log((2π (K(X) + 1))^j) / log X → 0` for each fixed `j`),
   has `unitPeriodFourierCoeff (Ψ_X) n = 0` for all `|n| ≤ K(X)`, yet `Ψ_X(0) = 1`, leaving uniform
   truncation error `1` at every scale `X`.

2. **Periodic smooth integration-by-parts Fourier decay**
   (`norm_unitPeriodFourierCoeff_le_iteratedDeriv_bound`):
   for any `1`-periodic `C^∞` function `f : ℝ → ℂ`, `r : ℕ`, and `n ≠ 0`, if
   `‖iteratedDeriv r f y‖ ≤ B_r` for all `y ∈ [0, 1]`, then
   `‖unitPeriodFourierCoeff f n‖ ≤ B_r / (2π |n|)^r`.

3. **Adaptive diagonal subpower Fourier cutoff theorem**
   (`exists_adaptive_subpower_fourier_cutoff`):
   given *any* nonnegative derivative-norm profile `M : ℕ → ℕ → ℝ` such that for each fixed `j : ℕ`
   eventually `M(j, X) ≤ X^(1 / 4)`, diagonal threshold selection constructs an integer cutoff
   `K_* : ℕ → ℕ` with `K_*(X) → ∞`, `log K_*(X) / log X → 0`, uniform `ℓ¹` Fourier norm bound
   `∑'_{n : ℤ} ‖c n‖ ≤ M(0, X) + M(2, X)`, and for every `B > 0`, eventually for all `X` and *all*
   coefficient sequences `c : ℤ → ℂ` satisfying `‖c n‖ ≤ M(r, X) / (2π |n|)^r` (`∀ n ≠ 0, r : ℕ`),
   `∑'_{n : ℤ} (if K_*(X) < |n| then ‖c n‖ else 0) ≤ X^(-B)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology ContDiff

noncomputable section
set_option autoImplicit false

/-! ## §1. Unit-Period Fourier Coefficients and Exponential Periodicity -/

/-- Unit-period Fourier coefficient `f̂(n) = ∫_0^1 f(y) exp(-2π i n y) dy`. -/
def unitPeriodFourierCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ y in (0 : ℝ)..1,
    f y * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (y : ℂ))

private lemma exp_two_pi_I :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    rfl
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_two_pi, Real.sin_two_pi]
  simp

private lemma exp_nat_mul_two_pi_I (k : ℕ) :
    Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Complex.exp_add, ih, exp_two_pi_I, mul_one]

private lemma exp_int_mul_two_pi_I (m : ℤ) :
    Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact_mod_cast exp_nat_mul_two_pi_I k
  · push_cast
    rw [neg_mul, Complex.exp_neg, exp_nat_mul_two_pi_I k, inv_one]

private lemma exp_freq_periodic (m : ℤ) (y : ℝ) :
    Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * ((y + 1 : ℝ) : ℂ)) =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (y : ℂ)) := by
  push_cast
  rw [mul_add, mul_one, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      by ring,
    exp_int_mul_two_pi_I m, mul_one]

private lemma norm_exp_imag_mul_real (a y : ℝ) :
    ‖Complex.exp (((a : ℂ) * Complex.I) * (y : ℂ))‖ = 1 := by
  have h : ((a : ℂ) * Complex.I) * (y : ℂ) = ((a * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (a * y)

private lemma hasDerivAt_exp_const_mul_ofReal (α : ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)))
      (α * Complex.exp (α * (y : ℂ))) y := by
  have hlin : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul α
  simpa only [mul_comm] using hlin.cexp

private lemma integral_exp_int_freq_eq_zero {m : ℤ} (hm : m ≠ 0) :
    (∫ y in (0 : ℝ)..1,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (y : ℂ))) = 0 := by
  let α : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact mul_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) hmC
  let F : ℝ → ℂ := fun y => α⁻¹ * Complex.exp (α * (y : ℂ))
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Complex.exp (α * (y : ℂ))) y := by
    intro y _
    have hd := (hasDerivAt_exp_const_mul_ofReal α y).const_mul α⁻¹
    have hcancel : α⁻¹ * (α * Complex.exp (α * (y : ℂ))) = Complex.exp (α * (y : ℂ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
    rw [hcancel] at hd
    exact hd
  have hint : IntervalIntegrable (fun y : ℝ => Complex.exp (α * (y : ℂ))) volume 0 1 := by
    have hcont : Continuous (fun y : ℝ => Complex.exp (α * (y : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, α]
  have hper := exp_freq_periodic m 0
  rw [zero_add] at hper
  rw [hper, sub_self]

/-! ## §2. Prescribed Subpower Cutoff Falsification (`Ψ_X(y) = cos(2π (K(X) + 1) y)`) -/

/-- The counterexample `1`-periodic cosine wave at frequency `K(X) + 1`. -/
def subpowerCounterexampleWave (K : ℕ → ℕ) (X : ℕ) (y : ℝ) : ℂ :=
  (Real.cos (2 * Real.pi * ((K X + 1 : ℕ) : ℝ) * y) : ℂ)

private lemma norm_iteratedDeriv_cos_mul_le (w0 : ℝ) (hw0 : 0 ≤ w0) :
    ∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j (fun t : ℝ => (Real.cos (w0 * t) : ℂ)) y‖ ≤ w0 ^ j := by
  let α₁ : ℂ := ((w0 : ℂ) * Complex.I)
  let α₂ : ℂ := -((w0 : ℂ) * Complex.I)
  have hcos_eq : (fun t : ℝ => (Real.cos (w0 * t) : ℂ)) =
      fun t : ℝ => ((1 / 2 : ℂ)) * Complex.exp (α₁ * (t : ℂ)) +
        ((1 / 2 : ℂ)) * Complex.exp (α₂ * (t : ℂ)) := by
    ext t
    rw [Complex.ofReal_cos, Complex.cos]
    dsimp only [α₁, α₂]
    have h1 : ((w0 * t : ℝ) : ℂ) * Complex.I = (w0 : ℂ) * Complex.I * (t : ℂ) := by
      push_cast; ring
    have h2 : -((w0 * t : ℝ) : ℂ) * Complex.I = -((w0 : ℂ) * Complex.I) * (t : ℂ) := by
      push_cast; ring
    rw [h1, h2]
    ring
  have hiter : ∀ j : ℕ,
      iteratedDeriv j (fun t : ℝ =>
        ((1 / 2 : ℂ)) * Complex.exp (α₁ * (t : ℂ)) +
          ((1 / 2 : ℂ)) * Complex.exp (α₂ * (t : ℂ))) =
        fun t : ℝ =>
          ((1 / 2 : ℂ) * α₁ ^ j) * Complex.exp (α₁ * (t : ℂ)) +
            ((1 / 2 : ℂ) * α₂ ^ j) * Complex.exp (α₂ * (t : ℂ)) := by
    intro j
    induction j with
    | zero =>
      ext t
      simp [iteratedDeriv_zero]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have hd1 := (hasDerivAt_exp_const_mul_ofReal α₁ t).const_mul ((1 / 2 : ℂ) * α₁ ^ k)
      have hd2 := (hasDerivAt_exp_const_mul_ofReal α₂ t).const_mul ((1 / 2 : ℂ) * α₂ ^ k)
      have hd12 : HasDerivAt
          (fun y : ℝ =>
            ((1 / 2 : ℂ) * α₁ ^ k) * Complex.exp (α₁ * (y : ℂ)) +
              ((1 / 2 : ℂ) * α₂ ^ k) * Complex.exp (α₂ * (y : ℂ)))
          (((1 / 2 : ℂ) * α₁ ^ k) * (α₁ * Complex.exp (α₁ * (t : ℂ))) +
            ((1 / 2 : ℂ) * α₂ ^ k) * (α₂ * Complex.exp (α₂ * (t : ℂ)))) t :=
        hd1.add hd2
      rw [hd12.deriv]
      simp only [pow_succ]
      ring
  intro j y
  rw [hcos_eq, hiter j]
  have hnorm_α1 : ‖α₁‖ = w0 := by
    dsimp only [α₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, Complex.norm_I, mul_one]
  have hnorm_α2 : ‖α₂‖ = w0 := by
    dsimp only [α₂]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0, Complex.norm_I,
      mul_one]
  have hexp1 : ‖Complex.exp (α₁ * (y : ℂ))‖ = 1 := by
    have h : α₁ * (y : ℂ) = (((w0 * y : ℝ) : ℂ)) * Complex.I := by
      dsimp only [α₁]; push_cast; ring
    rw [h]
    exact Complex.norm_exp_ofReal_mul_I _
  have hexp2 : ‖Complex.exp (α₂ * (y : ℂ))‖ = 1 := by
    have h : α₂ * (y : ℂ) = (((-(w0 * y) : ℝ) : ℂ)) * Complex.I := by
      dsimp only [α₂]; push_cast; ring
    rw [h]
    exact Complex.norm_exp_ofReal_mul_I _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp1, hexp2, mul_one, mul_one,
    norm_pow, norm_pow, hnorm_α1, hnorm_α2]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  linarith

/-- **Prescribed Subpower Cutoff Falsification:** for any sequence `K : ℕ → ℕ` with
`log(K(X) + 1) / log X → 0`, the `1`-periodic smooth cosine family `subpowerCounterexampleWave K X`
has `X^{o_j(1)}` fixed-order derivative bounds for every `j : ℕ`, zero Fourier coefficients across
`|n| ≤ K(X)`, and `Ψ_X(0) = 1` for every `X : ℕ`. -/
theorem prescribed_subpower_cutoff_counterexample {K : ℕ → ℕ}
    (hK_sub : Tendsto (fun X : ℕ => Real.log ((K X + 1 : ℕ) : ℝ) / Real.log (X : ℝ))
      atTop (𝓝 0)) :
    (∀ X : ℕ, ContDiff ℝ (⊤ : ℕ∞) (subpowerCounterexampleWave K X) ∧
      ∀ y : ℝ, subpowerCounterexampleWave K X (y + 1) = subpowerCounterexampleWave K X y) ∧
    (∀ j : ℕ,
      (∀ X : ℕ, ∀ y : ℝ,
        ‖iteratedDeriv j (subpowerCounterexampleWave K X) y‖ ≤
          (2 * Real.pi * ((K X + 1 : ℕ) : ℝ)) ^ j) ∧
      Tendsto (fun X : ℕ =>
        Real.log ((2 * Real.pi * ((K X + 1 : ℕ) : ℝ)) ^ j) / Real.log (X : ℝ)) atTop (𝓝 0)) ∧
    (∀ X : ℕ,
      (∀ n : ℤ, |n| ≤ (K X : ℤ) →
        unitPeriodFourierCoeff (subpowerCounterexampleWave K X) n = 0) ∧
      ‖subpowerCounterexampleWave K X 0 -
        ∑ n ∈ Finset.Icc (-(K X : ℤ)) (K X : ℤ),
          unitPeriodFourierCoeff (subpowerCounterexampleWave K X) n‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    unfold subpowerCounterexampleWave
    refine ⟨Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)), fun y => ?_⟩
    congr 1
    have hshift :
        2 * Real.pi * ((K X + 1 : ℕ) : ℝ) * (y + 1) =
          2 * Real.pi * ((K X + 1 : ℕ) : ℝ) * y + ((K X + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [hshift]
    simpa using Real.cos_add_nat_mul_two_pi (2 * Real.pi * ((K X + 1 : ℕ) : ℝ) * y) (K X + 1)
  · intro j
    refine ⟨fun X y => norm_iteratedDeriv_cos_mul_le _ (by positivity) j y, ?_⟩
    have hconst : Tendsto (fun X : ℕ => Real.log (2 * Real.pi) / Real.log (X : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum : Tendsto (fun X : ℕ =>
        (j : ℝ) * (Real.log (2 * Real.pi) / Real.log (X : ℝ) +
          Real.log ((K X + 1 : ℕ) : ℝ) / Real.log (X : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hconst.add hK_sub)
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X _
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    have hK1_pos : (0 : ℝ) < ((K X + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_pow, Real.log_mul h2pi_pos.ne' hK1_pos.ne', ← add_div, mul_div_assoc]
  · intro X
    have hzero : ∀ n : ℤ, |n| ≤ (K X : ℤ) →
        unitPeriodFourierCoeff (subpowerCounterexampleWave K X) n = 0 := by
      intro n hn
      let kℤ : ℤ := (K X : ℤ) + 1
      have hmp_ne : kℤ - n ≠ 0 := by
        have hle := (abs_le.mp hn).2
        dsimp only [kℤ]
        omega
      have hmm_ne : -kℤ - n ≠ 0 := by
        have hge := (abs_le.mp hn).1
        dsimp only [kℤ]
        omega
      unfold unitPeriodFourierCoeff subpowerCounterexampleWave
      have hintegrand : ∀ y : ℝ,
          (Real.cos (2 * Real.pi * ((K X + 1 : ℕ) : ℝ) * y) : ℂ) *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (y : ℂ)) =
            ((1 / 2 : ℂ)) *
              (Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((kℤ - n : ℤ) : ℂ)) * (y : ℂ)) +
                Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((-kℤ - n : ℤ) : ℂ)) * (y : ℂ))) := by
        intro y
        rw [Complex.ofReal_cos, Complex.cos]
        have ha1 : (((2 * Real.pi * ((K X + 1 : ℕ) : ℝ) * y : ℝ) : ℂ)) * Complex.I =
            (2 * (Real.pi : ℂ) * Complex.I * (kℤ : ℂ)) * (y : ℂ) := by
          dsimp only [kℤ]
          push_cast
          ring
        have ha2 : -(((2 * Real.pi * ((K X + 1 : ℕ) : ℝ) * y : ℝ) : ℂ)) * Complex.I =
            (2 * (Real.pi : ℂ) * Complex.I * (-(kℤ : ℂ))) * (y : ℂ) := by
          dsimp only [kℤ]
          push_cast
          ring
        rw [ha1, ha2, div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹, mul_assoc, add_mul,
          ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        congr 1
        · ring
        · congr 1
          · congr 1; ring
          · congr 1; ring
      simp_rw [hintegrand]
      have hcont1 : Continuous (fun y : ℝ =>
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((kℤ - n : ℤ) : ℂ)) * (y : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hcont2 : Continuous (fun y : ℝ =>
          Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((-kℤ - n : ℤ) : ℂ)) * (y : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
        integral_exp_int_freq_eq_zero hmp_ne, integral_exp_int_freq_eq_zero hmm_ne,
        add_zero, mul_zero]
    refine ⟨hzero, ?_⟩
    have hsum0 :
        (∑ n ∈ Finset.Icc (-(K X : ℤ)) (K X : ℤ),
          unitPeriodFourierCoeff (subpowerCounterexampleWave K X) n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => hzero n ?_
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact abs_le.mpr ⟨h1, h2⟩
    rw [hsum0, sub_zero]
    unfold subpowerCounterexampleWave
    simp

/-! ## §3. Periodic Smooth Integration-by-Parts Fourier Decay -/

private lemma periodic_iteratedDeriv {f : ℝ → ℂ} (hper : ∀ y : ℝ, f (y + 1) = f y) :
    ∀ (r : ℕ) (y : ℝ), iteratedDeriv r f (y + 1) = iteratedDeriv r f y := by
  intro r
  induction r with
  | zero =>
    intro y
    simpa using hper y
  | succ k ih =>
    intro y
    rw [iteratedDeriv_succ]
    have hcomp : deriv (fun t : ℝ => iteratedDeriv k f (t + 1)) y =
        deriv (iteratedDeriv k f) (y + 1) := by
      simpa using deriv_comp_add_const (iteratedDeriv k f) 1 y
    have hfun : (fun t : ℝ => iteratedDeriv k f (t + 1)) = iteratedDeriv k f :=
      funext ih
    rw [← hcomp, hfun]

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ContDiff.deriv' ih

private lemma unitPeriodFourierCoeff_eq_iteratedDeriv_integral
    {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hper : ∀ y : ℝ, f (y + 1) = f y)
    {n : ℤ} (hn : n ≠ 0) :
    ∀ r : ℕ,
      unitPeriodFourierCoeff f n =
        ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ r)⁻¹ *
          ∫ y in (0 : ℝ)..1,
            iteratedDeriv r f y *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (y : ℂ)) := by
  let β : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
  have hβ_ne : β ≠ 0 := by
    dsimp only [β]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
    exact mul_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
  intro r
  induction r with
  | zero =>
    simp [unitPeriodFourierCoeff]
  | succ k ih =>
    rw [ih]
    let g : ℝ → ℂ := iteratedDeriv k f
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_iteratedDeriv_top hf k
    have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
    have hg'_cont : Continuous (deriv g) := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv (k + 1) f) :=
        contDiff_iteratedDeriv_top hf (k + 1)
      rw [iteratedDeriv_succ] at h1
      exact h1.continuous
    have hg_cont : Continuous g := hg_smooth.continuous
    have hexp_cont : Continuous (fun y : ℝ => Complex.exp (-β * (y : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    let H : ℝ → ℂ := fun y => (-β)⁻¹ * (g y * Complex.exp (-β * (y : ℂ)))
    have hH_deriv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H
          ((-β)⁻¹ * (deriv g y * Complex.exp (-β * (y : ℂ))) +
            g y * Complex.exp (-β * (y : ℂ))) y := by
      intro y _
      have hd_prod := (hg_diff y).hasDerivAt.mul (hasDerivAt_exp_const_mul_ofReal (-β) y)
      have hd_H := hd_prod.const_mul (-β)⁻¹
      have hsimpl :
          (-β)⁻¹ * (deriv g y * Complex.exp (-β * (y : ℂ)) +
              g y * (-β * Complex.exp (-β * (y : ℂ)))) =
            (-β)⁻¹ * (deriv g y * Complex.exp (-β * (y : ℂ))) +
              g y * Complex.exp (-β * (y : ℂ)) := by
        rw [mul_add]
        congr 1
        rw [show g y * (-β * Complex.exp (-β * (y : ℂ))) =
            (-β) * (g y * Complex.exp (-β * (y : ℂ))) by ring,
          ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hβ_ne), one_mul]
      rwa [hsimpl] at hd_H
    have hint1 : IntervalIntegrable
        (fun y : ℝ => (-β)⁻¹ * (deriv g y * Complex.exp (-β * (y : ℂ)))) volume 0 1 :=
      (continuous_const.mul (hg'_cont.mul hexp_cont)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun y : ℝ => g y * Complex.exp (-β * (y : ℂ))) volume 0 1 :=
      (hg_cont.mul hexp_cont).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hint1.add hint2)
    have hH_per : H 1 - H 0 = 0 := by
      dsimp only [H, g]
      have hgp := periodic_iteratedDeriv hper k 0
      rw [zero_add] at hgp
      have hep : Complex.exp (-β * ((1 : ℝ) : ℂ)) = Complex.exp (-β * ((0 : ℝ) : ℂ)) := by
        have h := exp_freq_periodic (-n) 0
        rw [zero_add] at h
        have hnegβ : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) = -β := by
          dsimp only [β]; push_cast; ring
        rwa [hnegβ] at h
      rw [hgp, hep, sub_self]
    rw [hH_per, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul] at hftc
    have hstep :
        (∫ y in (0 : ℝ)..1, g y * Complex.exp (-β * (y : ℂ))) =
          β⁻¹ * ∫ y in (0 : ℝ)..1, deriv g y * Complex.exp (-β * (y : ℂ)) := by
      have hneg_inv : -((-β)⁻¹) = β⁻¹ := by rw [inv_neg, neg_neg]
      have h1 : (∫ y in (0 : ℝ)..1, g y * Complex.exp (-β * (y : ℂ))) =
          -((-β)⁻¹ * ∫ y in (0 : ℝ)..1, deriv g y * Complex.exp (-β * (y : ℂ))) :=
        eq_neg_of_add_eq_zero_right hftc
      rw [h1, ← neg_mul, hneg_inv]
    change (β ^ k)⁻¹ * (∫ y in (0 : ℝ)..1, g y * Complex.exp (-β * (y : ℂ))) =
      (β ^ (k + 1))⁻¹ * ∫ y in (0 : ℝ)..1, iteratedDeriv (k + 1) f y * Complex.exp (-β * (y : ℂ))
    rw [hstep, ← iteratedDeriv_succ, ← mul_assoc, ← mul_inv, pow_succ]

/-- **Periodic Smooth Integration-by-Parts Fourier Coefficient Bound:**
if `f : ℝ → ℂ` is `C^∞` and `1`-periodic with `‖D^r f(y)‖ ≤ B_r` on `[0, 1]`, then for all `n ≠ 0`,
`‖unitPeriodFourierCoeff f n‖ ≤ B_r / (2π |n|)^r`. -/
theorem norm_unitPeriodFourierCoeff_le_iteratedDeriv_bound
    {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hper : ∀ y : ℝ, f (y + 1) = f y)
    {r : ℕ} {Br : ℝ} (hBr : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv r f y‖ ≤ Br)
    {n : ℤ} (hn : n ≠ 0) :
    ‖unitPeriodFourierCoeff f n‖ ≤ Br / (2 * Real.pi * |(n : ℝ)|) ^ r := by
  rw [unitPeriodFourierCoeff_eq_iteratedDeriv_integral hf hper hn r, norm_mul, norm_inv, norm_pow]
  have hnorm_β : ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_β]
  have hint_bound :
      ‖∫ y in (0 : ℝ)..1,
          iteratedDeriv r f y *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (y : ℂ))‖ ≤ Br := by
    have hpt : ∀ y ∈ Set.uIoc (0 : ℝ) 1,
        ‖iteratedDeriv r f y *
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (y : ℂ))‖ ≤ Br := by
      intro y hy
      rw [Set.uIoc_of_le zero_le_one] at hy
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      rw [norm_mul]
      have hexp1 :
          ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (y : ℂ))‖ = 1 := by
        have hrew : -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) =
            (((-2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [hrew]
        exact norm_exp_imag_mul_real (-2 * Real.pi * (n : ℝ)) y
      rw [hexp1, mul_one]
      exact hBr y hyIcc
    have hraw := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa using hraw
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (pow_nonneg (by positivity) r))

/-! ## §4. Adaptive Diagonal Subpower Fourier Cutoff Theorem -/

private lemma summable_inv_int_sq_off_zero :
    Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) ∧
      (∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) ≤ 4 := by
  let w : ℕ → ℝ := fun k => if k = 0 then 0 else 1 / (k : ℝ) ^ 2
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by dsimp only [w]; split_ifs <;> positivity
  have hw_le : ∀ k, w k ≤ 1 / (k : ℝ) ^ 2 := fun k => by
    dsimp only [w]
    split_ifs
    · positivity
    · exact le_rfl
  have hw_sum : Summable w :=
    Summable.of_nonneg_of_le hw_nn hw_le (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hw_le2 : ∑' k : ℕ, w k ≤ 2 := by
    refine hw_sum.tsum_le_of_sum_le fun s => ?_
    let M := s.sup id
    by_cases hM : 2 ≤ M
    · have hsub : s.erase 0 ⊆ insert 1 (Finset.Icc 2 M) := by
        intro k hk
        rcases Finset.mem_erase.mp hk with ⟨hk0, hks⟩
        have hle : k ≤ M := Finset.le_sup (f := id) hks
        by_cases hk1 : k = 1
        · subst hk1; exact Finset.mem_insert_self 1 _
        · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
      have hsum_s : ∑ k ∈ s, w k = ∑ k ∈ s.erase 0, 1 / (k : ℝ) ^ 2 := by
        by_cases h0 : 0 ∈ s
        · rw [← Finset.add_sum_erase s w h0]
          have hw0 : w 0 = 0 := if_pos rfl
          rw [hw0, zero_add]
          refine Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
        · rw [Finset.erase_eq_of_notMem h0]
          refine Finset.sum_congr rfl fun k hk =>
            if_neg (fun (h : k = 0) => h0 (h ▸ hk))
      rw [hsum_s]
      have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        (by positivity : (0 : ℝ) ≤ 1 / (i : ℝ) ^ 2)
      rw [Finset.sum_insert (by simp)] at hle1
      have htail := _root_.RHTower.sum_inv_sq_tail_le (D := 1) le_rfl M
      norm_num at hle1 htail
      simp only [one_div] at hle1 htail ⊢
      linarith
    · have hsub : s.erase 0 ⊆ ({1} : Finset ℕ) := by
        intro k hk
        rcases Finset.mem_erase.mp hk with ⟨hk0, hks⟩
        have hle : k ≤ M := Finset.le_sup (f := id) hks
        exact Finset.mem_singleton.mpr (by omega)
      have hsum_s : ∑ k ∈ s, w k = ∑ k ∈ s.erase 0, 1 / (k : ℝ) ^ 2 := by
        by_cases h0 : 0 ∈ s
        · rw [← Finset.add_sum_erase s w h0]
          have hw0 : w 0 = 0 := if_pos rfl
          rw [hw0, zero_add]
          refine Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
        · rw [Finset.erase_eq_of_notMem h0]
          refine Finset.sum_congr rfl fun k hk =>
            if_neg (fun (h : k = 0) => h0 (h ▸ hk))
      rw [hsum_s]
      have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        (by positivity : (0 : ℝ) ≤ 1 / (i : ℝ) ^ 2)
      norm_num at hle1
      simp only [one_div] at hle1 ⊢
      linarith
  let gPos : ℤ → ℝ := fun n => if 0 < n then 1 / (n : ℝ) ^ 2 else 0
  let gNeg : ℤ → ℝ := fun n => if n < 0 then 1 / (n : ℝ) ^ 2 else 0
  have hinj_pos : Function.Injective (fun k : ℕ => (k : ℤ)) := Nat.cast_injective
  have hout_pos : ∀ n : ℤ, n ∉ Set.range (fun k : ℕ => (k : ℤ)) → gPos n = 0 := by
    intro n hn
    dsimp only [gPos]
    rw [if_neg]
    intro hpos
    exact hn ⟨n.toNat, Int.toNat_of_nonneg hpos.le⟩
  have hPos_eq : ∀ k : ℕ, gPos (k : ℤ) = w k := by
    intro k
    dsimp only [gPos, w]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
      rw [if_pos hkZ, if_neg hk.ne']
      push_cast
      rfl
  have hgPos_sum : Summable gPos := by
    rw [← Function.Injective.summable_iff hinj_pos hout_pos]
    exact hw_sum.congr fun k => (hPos_eq k).symm
  have hgPos_tsum : ∑' n : ℤ, gPos n ≤ 2 := by
    have hsupp_pos : Function.support gPos ⊆ Set.range (fun k : ℕ => (k : ℤ)) :=
      fun n hn => Classical.byContradiction fun hnr => hn (hout_pos n hnr)
    rw [← Function.Injective.tsum_eq hinj_pos hsupp_pos]
    simpa only [hPos_eq] using hw_le2
  have hinj_neg : Function.Injective (fun k : ℕ => -(k : ℤ)) :=
    fun a b h => Nat.cast_injective (neg_inj.mp h)
  have hout_neg : ∀ n : ℤ, n ∉ Set.range (fun k : ℕ => -(k : ℤ)) → gNeg n = 0 := by
    intro n hn
    dsimp only [gNeg]
    rw [if_neg]
    intro hneg
    refine hn ⟨(-n).toNat, ?_⟩
    dsimp only
    have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    rw [h1, neg_neg]
  have hNeg_eq : ∀ k : ℕ, gNeg (-(k : ℤ)) = w k := by
    intro k
    dsimp only [gNeg, w]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hkZ : -(k : ℤ) < 0 := by
        have : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
        omega
      rw [if_pos hkZ, if_neg hk.ne']
      push_cast
      rw [neg_sq]
  have hgNeg_sum : Summable gNeg := by
    rw [← Function.Injective.summable_iff hinj_neg hout_neg]
    exact hw_sum.congr fun k => (hNeg_eq k).symm
  have hgNeg_tsum : ∑' n : ℤ, gNeg n ≤ 2 := by
    have hsupp_neg : Function.support gNeg ⊆ Set.range (fun k : ℕ => -(k : ℤ)) :=
      fun n hn => Classical.byContradiction fun hnr => hn (hout_neg n hnr)
    rw [← Function.Injective.tsum_eq hinj_neg hsupp_neg]
    simpa only [hNeg_eq] using hw_le2
  have hdecomp : ∀ n : ℤ,
      (if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) = gPos n + gNeg n := by
    intro n
    dsimp only [gPos, gNeg]
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · have hne : n ≠ 0 := by omega
      have hnlt : ¬ 0 < n := by omega
      simp [hne, hlt, hnlt]
    · simp
    · have hne : n ≠ 0 := by omega
      have hngt : ¬ n < 0 := by omega
      simp [hne, hgt, hngt]
  refine ⟨(hgPos_sum.add hgNeg_sum).congr fun n => (hdecomp n).symm, ?_⟩
  simp_rw [hdecomp]
  rw [hgPos_sum.tsum_add hgNeg_sum]
  linarith

/-- Strictly increasing diagonal threshold sequence dominating `Tseq m` and `exp(m^2)`. -/
private noncomputable def adaptiveThresholdSeq (Tseq : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 =>
      max (adaptiveThresholdSeq Tseq k + 1)
        (max (Tseq (k + 1)) (Nat.ceil (Real.exp (((k + 1 : ℕ) : ℝ) ^ 2)) + 2))

private lemma adaptiveThresholdSeq_strictMono (Tseq : ℕ → ℕ) :
    StrictMono (adaptiveThresholdSeq Tseq) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [adaptiveThresholdSeq]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma adaptiveThresholdSeq_ge_add_two (Tseq : ℕ → ℕ) (m : ℕ) :
    m + 2 ≤ adaptiveThresholdSeq Tseq m := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 : adaptiveThresholdSeq Tseq k + 1 ≤ adaptiveThresholdSeq Tseq (k + 1) :=
      le_max_left _ _
    omega

private lemma adaptiveThresholdSeq_ge_Tseq (Tseq : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Tseq m ≤ adaptiveThresholdSeq Tseq m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [adaptiveThresholdSeq]
  exact (le_max_left _ _).trans (le_max_right _ _)

private lemma adaptiveThresholdSeq_gt_exp (Tseq : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp ((m : ℝ) ^ 2) < (adaptiveThresholdSeq Tseq m : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hle : Nat.ceil (Real.exp (((k + 1 : ℕ) : ℝ) ^ 2)) + 2 ≤
      adaptiveThresholdSeq Tseq (k + 1) := by
    simp only [adaptiveThresholdSeq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hceil : Real.exp (((k + 1 : ℕ) : ℝ) ^ 2) ≤
      (Nat.ceil (Real.exp (((k + 1 : ℕ) : ℝ) ^ 2)) : ℝ) := Nat.le_ceil _
  have hcast : ((Nat.ceil (Real.exp (((k + 1 : ℕ) : ℝ) ^ 2)) + 2 : ℕ) : ℝ) ≤
      (adaptiveThresholdSeq Tseq (k + 1) : ℝ) := by exact_mod_cast hle
  push_cast at hceil hcast ⊢
  linarith

private noncomputable def adaptiveActiveSet (Tseq : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun m : ℕ => adaptiveThresholdSeq Tseq m ≤ X)
    (fun m => Nat.decLe (adaptiveThresholdSeq Tseq m) X) (Finset.Icc 2 X)

private lemma two_mem_adaptiveActiveSet (Tseq : ℕ → ℕ) {X : ℕ}
    (h : adaptiveThresholdSeq Tseq 2 ≤ X) :
    2 ∈ adaptiveActiveSet Tseq X := by
  have h2 : 2 ≤ adaptiveThresholdSeq Tseq 2 := by
    have := adaptiveThresholdSeq_ge_add_two Tseq 2; omega
  exact @Finset.mem_filter ℕ (fun m : ℕ => adaptiveThresholdSeq Tseq m ≤ X)
    (fun m => Nat.decLe (adaptiveThresholdSeq Tseq m) X) (Finset.Icc 2 X) 2 |>.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, h2.trans h⟩, h⟩

private noncomputable def adaptiveIndexOf (Tseq : ℕ → ℕ) (X : ℕ) : ℕ :=
  if h : adaptiveThresholdSeq Tseq 2 ≤ X then
    (adaptiveActiveSet Tseq X).sup' ⟨2, two_mem_adaptiveActiveSet Tseq h⟩ id
  else 2

private lemma two_le_adaptiveIndexOf (Tseq : ℕ → ℕ) (X : ℕ) :
    2 ≤ adaptiveIndexOf Tseq X := by
  unfold adaptiveIndexOf
  split_ifs with h
  · exact Finset.le_sup' (f := id) (two_mem_adaptiveActiveSet Tseq h)
  · exact le_rfl

private lemma adaptiveIndexOf_spec (Tseq : ℕ → ℕ) {X : ℕ}
    (hX : adaptiveThresholdSeq Tseq 2 ≤ X) :
    adaptiveThresholdSeq Tseq (adaptiveIndexOf Tseq X) ≤ X := by
  have hmem : adaptiveIndexOf Tseq X ∈ adaptiveActiveSet Tseq X := by
    rcases Finset.exists_mem_eq_sup' (s := adaptiveActiveSet Tseq X)
        ⟨2, two_mem_adaptiveActiveSet Tseq hX⟩ (id : ℕ → ℕ) with ⟨m, hm, hm_eq⟩
    have hdef : adaptiveIndexOf Tseq X =
        (adaptiveActiveSet Tseq X).sup' ⟨2, two_mem_adaptiveActiveSet Tseq hX⟩ id :=
      dif_pos hX
    rw [hdef, hm_eq]
    exact hm
  exact (@Finset.mem_filter ℕ (fun m : ℕ => adaptiveThresholdSeq Tseq m ≤ X)
    (fun m => Nat.decLe (adaptiveThresholdSeq Tseq m) X) (Finset.Icc 2 X) _ |>.mp hmem).2

private lemma le_adaptiveIndexOf_of_threshold_le (Tseq : ℕ → ℕ) {m X : ℕ}
    (hm : 2 ≤ m) (hXm : adaptiveThresholdSeq Tseq m ≤ X) :
    m ≤ adaptiveIndexOf Tseq X := by
  have hX2 : adaptiveThresholdSeq Tseq 2 ≤ X :=
    ((adaptiveThresholdSeq_strictMono Tseq).monotone hm).trans hXm
  unfold adaptiveIndexOf
  rw [dif_pos hX2]
  have hm_le_X : m ≤ X :=
    (by have := adaptiveThresholdSeq_ge_add_two Tseq m; omega :
      m ≤ adaptiveThresholdSeq Tseq m).trans hXm
  have hmem : m ∈ adaptiveActiveSet Tseq X :=
    @Finset.mem_filter ℕ (fun k : ℕ => adaptiveThresholdSeq Tseq k ≤ X)
      (fun k => Nat.decLe (adaptiveThresholdSeq Tseq k) X) (Finset.Icc 2 X) m |>.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm, hm_le_X⟩, hXm⟩
  exact Finset.le_sup' (f := id) hmem

private lemma adaptiveIndexOf_sq_le_log (Tseq : ℕ → ℕ) {X : ℕ}
    (hX : adaptiveThresholdSeq Tseq 2 ≤ X) :
    ((adaptiveIndexOf Tseq X : ℝ) ^ 2) ≤ Real.log (X : ℝ) := by
  have hm1 : 1 ≤ adaptiveIndexOf Tseq X :=
    le_trans (by omega) (two_le_adaptiveIndexOf Tseq X)
  have hexp_lt : Real.exp ((adaptiveIndexOf Tseq X : ℝ) ^ 2) < (X : ℝ) :=
    (adaptiveThresholdSeq_gt_exp Tseq hm1).trans_le
      (by exact_mod_cast adaptiveIndexOf_spec Tseq hX)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_lt.le
  rwa [Real.log_exp] at hlog

private noncomputable def adaptiveCutoffOf (Tseq : ℕ → ℕ) (X : ℕ) : ℕ :=
  max 1 (Nat.ceil ((X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ))))

private lemma rpow_le_adaptiveCutoffOf (Tseq : ℕ → ℕ) (X : ℕ) :
    (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ)) ≤ (adaptiveCutoffOf Tseq X : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

private lemma adaptiveCutoffOf_tendsto_atTop (Tseq : ℕ → ℕ) :
    Tendsto (adaptiveCutoffOf Tseq) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  refine eventually_atTop.mpr ⟨adaptiveThresholdSeq Tseq (max 2 B), fun X hX => ?_⟩
  have hm₀2 : 2 ≤ max 2 B := le_max_left 2 B
  have hX2 : adaptiveThresholdSeq Tseq 2 ≤ X :=
    ((adaptiveThresholdSeq_strictMono Tseq).monotone hm₀2).trans hX
  have hm_ge : max 2 B ≤ adaptiveIndexOf Tseq X :=
    le_adaptiveIndexOf_of_threshold_le Tseq hm₀2 hX
  have hm_pos : (0 : ℝ) < (adaptiveIndexOf Tseq X : ℝ) := by
    have := two_le_adaptiveIndexOf Tseq X; positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have := (adaptiveThresholdSeq_ge_add_two Tseq 2).trans hX2; positivity
  have hlog_div : (adaptiveIndexOf Tseq X : ℝ) ≤
      Real.log (X : ℝ) / (adaptiveIndexOf Tseq X : ℝ) := by
    rw [le_div_iff₀ hm_pos, ← sq]
    exact adaptiveIndexOf_sq_le_log Tseq hX2
  have hrpow_ge : (B : ℝ) ≤ (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ)) := by
    rw [Real.rpow_def_of_pos hX_pos, mul_one_div]
    have hB_le_m : (B : ℝ) ≤ (adaptiveIndexOf Tseq X : ℝ) := by
      exact_mod_cast (le_max_right 2 B).trans hm_ge
    have hlin : (B : ℝ) ≤ Real.exp (B : ℝ) := by
      linarith [Real.add_one_le_exp (B : ℝ)]
    exact hlin.trans (Real.exp_le_exp.mpr (hB_le_m.trans hlog_div))
  exact_mod_cast hrpow_ge.trans (rpow_le_adaptiveCutoffOf Tseq X)

private lemma adaptiveCutoffOf_log_div_tendsto_zero (Tseq : ℕ → ℕ) :
    Tendsto (fun X : ℕ => Real.log (adaptiveCutoffOf Tseq X : ℝ) / Real.log (X : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (adaptiveThresholdSeq Tseq (max 2 (Nat.ceil (2 / ε) + 1)))
      (Nat.ceil (Real.exp (2 * Real.log 2 / ε)) + 2), fun X hX => ?_⟩
  have hXm0 : adaptiveThresholdSeq Tseq (max 2 (Nat.ceil (2 / ε) + 1)) ≤ X :=
    (le_max_left _ _).trans hX
  have hm₀2 : 2 ≤ max 2 (Nat.ceil (2 / ε) + 1) := le_max_left 2 _
  have hX2 : adaptiveThresholdSeq Tseq 2 ≤ X :=
    ((adaptiveThresholdSeq_strictMono Tseq).monotone hm₀2).trans hXm0
  have hm_ge : max 2 (Nat.ceil (2 / ε) + 1) ≤ adaptiveIndexOf Tseq X :=
    le_adaptiveIndexOf_of_threshold_le Tseq hm₀2 hXm0
  have hm_pos : (0 : ℝ) < (adaptiveIndexOf Tseq X : ℝ) := by
    have := two_le_adaptiveIndexOf Tseq X; positivity
  have hX_ge4 : 4 ≤ X := (adaptiveThresholdSeq_ge_add_two Tseq 2).trans hX2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hrpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
  have hK_ge1 : (1 : ℝ) ≤ (adaptiveCutoffOf Tseq X : ℝ) :=
    hrpow_ge1.trans (rpow_le_adaptiveCutoffOf Tseq X)
  have hK_le : (adaptiveCutoffOf Tseq X : ℝ) ≤
      2 * (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ)) := by
    have hceil_lt :
        (Nat.ceil ((X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ))) : ℝ) <
          (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmax : (adaptiveCutoffOf Tseq X : ℝ) =
        max (1 : ℝ) (Nat.ceil ((X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ))) : ℝ) := by
      unfold adaptiveCutoffOf
      rw [Nat.cast_max, Nat.cast_one]
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have hquot_nn : 0 ≤ Real.log (adaptiveCutoffOf Tseq X : ℝ) / Real.log (X : ℝ) :=
    div_nonneg (Real.log_nonneg hK_ge1) hlogX_pos.le
  have hquot_le :
      Real.log (adaptiveCutoffOf Tseq X : ℝ) / Real.log (X : ℝ) ≤
        Real.log 2 / Real.log (X : ℝ) + 1 / (adaptiveIndexOf Tseq X : ℝ) := by
    have hrpow_pos : 0 < (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ)) :=
      Real.rpow_pos_of_pos hX_pos _
    have hlogK : Real.log (adaptiveCutoffOf Tseq X : ℝ) ≤
        Real.log 2 + (1 / (adaptiveIndexOf Tseq X : ℝ)) * Real.log (X : ℝ) := by
      calc
        Real.log (adaptiveCutoffOf Tseq X : ℝ)
          ≤ Real.log (2 * (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ))) :=
            Real.log_le_log (by positivity) hK_le
        _ = Real.log 2 + Real.log ((X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ))) :=
            Real.log_mul two_ne_zero hrpow_pos.ne'
        _ = Real.log 2 + (1 / (adaptiveIndexOf Tseq X : ℝ)) * Real.log (X : ℝ) := by
            rw [Real.log_rpow hX_pos]
    calc
      Real.log (adaptiveCutoffOf Tseq X : ℝ) / Real.log (X : ℝ)
        ≤ (Real.log 2 + (1 / (adaptiveIndexOf Tseq X : ℝ)) * Real.log (X : ℝ)) /
            Real.log (X : ℝ) :=
          div_le_div_of_nonneg_right hlogK hlogX_pos.le
      _ = Real.log 2 / Real.log (X : ℝ) + 1 / (adaptiveIndexOf Tseq X : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ hlogX_pos.ne']
  have hterm2_lt : 1 / (adaptiveIndexOf Tseq X : ℝ) < ε / 2 := by
    have hm_gt : 2 / ε < (adaptiveIndexOf Tseq X : ℝ) := by
      have h1 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 / ε) + 1 ≤ adaptiveIndexOf Tseq X :=
        (le_max_right 2 _).trans hm_ge
      have h2R : ((Nat.ceil (2 / ε) + 1 : ℕ) : ℝ) ≤ (adaptiveIndexOf Tseq X : ℝ) := by
        exact_mod_cast h2
      push_cast at h2R
      linarith
    rw [div_lt_iff₀ hm_pos]
    have hmul := (div_lt_iff₀ hε).mp hm_gt
    have hcomm : (ε / 2) * (adaptiveIndexOf Tseq X : ℝ) =
        ((adaptiveIndexOf Tseq X : ℝ) * ε) / 2 := by ring
    linarith
  have hterm1_lt : Real.log 2 / Real.log (X : ℝ) < ε / 2 := by
    have hexp_lt_X : Real.exp (2 * Real.log 2 / ε) < (X : ℝ) := by
      have h1 : Real.exp (2 * Real.log 2 / ε) ≤
          (Nat.ceil (Real.exp (2 * Real.log 2 / ε)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.exp (2 * Real.log 2 / ε)) + 2 ≤ X :=
        (le_max_right _ _).trans hX
      have h2R : ((Nat.ceil (Real.exp (2 * Real.log 2 / ε)) + 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast h2
      push_cast at h2R
      linarith
    have hlog_gt : 2 * Real.log 2 / ε < Real.log (X : ℝ) := by
      have hl := Real.log_lt_log (Real.exp_pos _) hexp_lt_X
      rwa [Real.log_exp] at hl
    rw [div_lt_iff₀ hlogX_pos]
    have hmul := (div_lt_iff₀ hε).mp hlog_gt
    have hcomm : (ε / 2) * Real.log (X : ℝ) = (Real.log (X : ℝ) * ε) / 2 := by ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hquot_nn]
  linarith

private lemma fourier_l1_norm_le_profile
    {M0 M2 : ℝ} (hM2_nn : 0 ≤ M2) (c : ℤ → ℂ) (hc0 : ‖c 0‖ ≤ M0)
    (hc2 : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ M2 / (2 * Real.pi * |(n : ℝ)|) ^ 2) :
    Summable (fun n : ℤ => ‖c n‖) ∧ (∑' n : ℤ, ‖c n‖) ≤ M0 + M2 := by
  obtain ⟨hinv_sum, hinv_le4⟩ := summable_inv_int_sq_off_zero
  have hpi_ge2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h4pi2 : (16 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [hpi_ge2]
  have hzero_sum : Summable (fun n : ℤ => if n = 0 then M0 else 0) :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun n hn =>
      if_neg (Finset.notMem_singleton.mp hn)
  have hmaj_sum :
      Summable (fun n : ℤ =>
        (if n = 0 then M0 else 0) +
          (M2 / (2 * Real.pi) ^ 2) * (if n = 0 then 0 else 1 / ((n : ℝ) ^ 2))) :=
    hzero_sum.add (hinv_sum.mul_left _)
  have hle_maj : ∀ n : ℤ,
      ‖c n‖ ≤ (if n = 0 then M0 else 0) +
        (M2 / (2 * Real.pi) ^ 2) * (if n = 0 then 0 else 1 / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simpa using hc0
    · rw [if_neg hn, zero_add, if_neg hn]
      have h2 := hc2 n hn
      rwa [mul_pow, sq_abs, div_mul_eq_div_div, ← mul_one_div] at h2
  have hc_sum : Summable (fun n : ℤ => ‖c n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_maj hmaj_sum
  refine ⟨hc_sum, (Summable.tsum_le_tsum hle_maj hc_sum hmaj_sum).trans ?_⟩
  rw [hzero_sum.tsum_add (hinv_sum.mul_left _),
    tsum_eq_single 0 (fun n hn => if_neg hn), if_pos rfl, tsum_mul_left]
  have h1 : M2 / (2 * Real.pi) ^ 2 ≤ M2 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h4pi2, hM2_nn]
  have h2 : (M2 / (2 * Real.pi) ^ 2) *
      (∑' n : ℤ, if n = 0 then (0 : ℝ) else 1 / ((n : ℝ) ^ 2)) ≤ (M2 / 16) * 4 :=
    mul_le_mul h1 hinv_le4
      (tsum_nonneg fun n => by split_ifs <;> positivity) (by positivity)
  linarith

private lemma adaptiveCutoffOf_tail_pointwise_le
    {M : ℕ → ℕ → ℝ} (hM_nn : ∀ j X : ℕ, 0 ≤ M j X)
    (Tseq : ℕ → ℕ)
    (hT : ∀ m X : ℕ, Tseq m ≤ X → ∀ j ≤ m ^ 2, M j X ≤ (X : ℝ) ^ (1 / 4 : ℝ))
    {B : ℝ} {X : ℕ}
    (hX : adaptiveThresholdSeq Tseq (max 2 (Nat.ceil B + 2)) ≤ X)
    (c : ℤ → ℂ)
    (hcr : ∀ (r : ℕ) (n : ℤ), n ≠ 0 → ‖c n‖ ≤ M r X / (2 * Real.pi * |(n : ℝ)|) ^ r) :
    (∑' n : ℤ, if (adaptiveCutoffOf Tseq X : ℝ) < |(n : ℝ)| then ‖c n‖ else 0) ≤
      (X : ℝ) ^ (-B) := by
  have hm₀2 : 2 ≤ max 2 (Nat.ceil B + 2) := le_max_left 2 _
  have hX2 : adaptiveThresholdSeq Tseq 2 ≤ X :=
    ((adaptiveThresholdSeq_strictMono Tseq).monotone hm₀2).trans hX
  have hm_ge_m0 : max 2 (Nat.ceil B + 2) ≤ adaptiveIndexOf Tseq X :=
    le_adaptiveIndexOf_of_threshold_le Tseq hm₀2 hX
  have hm_ge2 : 2 ≤ adaptiveIndexOf Tseq X := hm₀2.trans hm_ge_m0
  have hr_ge4 : 4 ≤ (adaptiveIndexOf Tseq X) ^ 2 := by nlinarith [hm_ge2]
  have hX_ge_Xm : adaptiveThresholdSeq Tseq (adaptiveIndexOf Tseq X) ≤ X :=
    adaptiveIndexOf_spec Tseq hX2
  have hT_le_X : Tseq (adaptiveIndexOf Tseq X) ≤ X :=
    (adaptiveThresholdSeq_ge_Tseq Tseq (by omega)).trans hX_ge_Xm
  have hMr_le : M ((adaptiveIndexOf Tseq X) ^ 2) X ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    hT (adaptiveIndexOf Tseq X) X hT_le_X ((adaptiveIndexOf Tseq X) ^ 2) le_rfl
  have hX_ge4 : 4 ≤ X := (adaptiveThresholdSeq_ge_add_two Tseq 2).trans hX2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hK_ge_rpow :
      (X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ)) ≤ (adaptiveCutoffOf Tseq X : ℝ) :=
    rpow_le_adaptiveCutoffOf Tseq X
  have hK_pos : (0 : ℝ) < (adaptiveCutoffOf Tseq X : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hK_ge_rpow
  obtain ⟨hinv_sum, hinv_le4⟩ := summable_inv_int_sq_off_zero
  have hMr_nn : 0 ≤ M ((adaptiveIndexOf Tseq X) ^ 2) X :=
    hM_nn ((adaptiveIndexOf Tseq X) ^ 2) X
  have hpt_le : ∀ n : ℤ,
      (if (adaptiveCutoffOf Tseq X : ℝ) < |(n : ℝ)| then ‖c n‖ else 0) ≤
        ((M ((adaptiveIndexOf Tseq X) ^ 2) X /
            (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2)) *
          ((adaptiveCutoffOf Tseq X : ℝ) ^
            ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹) *
        (if n = 0 then 0 else 1 / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases hgt : (adaptiveCutoffOf Tseq X : ℝ) < |(n : ℝ)|
    · have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hgt; linarith
      rw [if_pos hgt, if_neg hn0]
      have hcn := hcr ((adaptiveIndexOf Tseq X) ^ 2) n hn0
      have hr_split : (adaptiveIndexOf Tseq X) ^ 2 =
          ((adaptiveIndexOf Tseq X) ^ 2 - 2) + 2 := by omega
      have hpow_ge :
          (adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2) ≤
            |(n : ℝ)| ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2) :=
        pow_le_pow_left₀ hK_pos.le hgt.le _
      have hinv_le :
          (|(n : ℝ)| ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ ≤
            ((adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ :=
        inv_anti₀ (pow_pos hK_pos _) hpow_ge
      have hpow_n :
          |(n : ℝ)| ^ ((adaptiveIndexOf Tseq X) ^ 2) =
            |(n : ℝ)| ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2) * (n : ℝ) ^ 2 := by
        conv_lhs => rw [hr_split]
        rw [pow_add, sq_abs]
      refine hcn.trans ?_
      rw [mul_pow, div_mul_eq_div_div, hpow_n, div_mul_eq_div_div,
        div_eq_mul_inv _ ((n : ℝ) ^ 2),
        div_eq_mul_inv _ (|(n : ℝ)| ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2)),
        ← one_div ((n : ℝ) ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hinv_le (div_nonneg hMr_nn (pow_nonneg (by positivity) _))
    · rw [if_neg hgt]
      split_ifs <;> positivity
  have htail_sum :
      Summable (fun n : ℤ =>
        if (adaptiveCutoffOf Tseq X : ℝ) < |(n : ℝ)| then ‖c n‖ else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hpt_le (hinv_sum.mul_left _)
  have htsum_le :
      (∑' n : ℤ, if (adaptiveCutoffOf Tseq X : ℝ) < |(n : ℝ)| then ‖c n‖ else 0) ≤
        4 * ((M ((adaptiveIndexOf Tseq X) ^ 2) X /
            (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2)) *
          ((adaptiveCutoffOf Tseq X : ℝ) ^
            ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹) := by
    refine (Summable.tsum_le_tsum hpt_le htail_sum (hinv_sum.mul_left _)).trans ?_
    rw [tsum_mul_left]
    have hsc : 0 ≤ (M ((adaptiveIndexOf Tseq X) ^ 2) X /
        (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2)) *
      ((adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ := by positivity
    nlinarith [hinv_le4, hsc]
  have h2pi_pow : (16 : ℝ) ≤ (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2) := by
    have h4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc
      (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 * Real.pi) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ ≤ (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2) :=
          pow_le_pow_right₀ (by linarith) hr_ge4
  have h4scale_le :
      4 * ((M ((adaptiveIndexOf Tseq X) ^ 2) X /
          (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2)) *
        ((adaptiveCutoffOf Tseq X : ℝ) ^
          ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹) ≤
        (X : ℝ) ^ (1 / 4 : ℝ) *
          ((adaptiveCutoffOf Tseq X : ℝ) ^
            ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ := by
    have h4div :
        4 * (M ((adaptiveIndexOf Tseq X) ^ 2) X /
          (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2)) ≤
          M ((adaptiveIndexOf Tseq X) ^ 2) X := by
      have h1 : M ((adaptiveIndexOf Tseq X) ^ 2) X /
          (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2) ≤
          M ((adaptiveIndexOf Tseq X) ^ 2) X / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [h2pi_pow, hMr_nn]
      linarith
    calc
      4 * ((M ((adaptiveIndexOf Tseq X) ^ 2) X /
          (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2)) *
        ((adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹)
        = (4 * (M ((adaptiveIndexOf Tseq X) ^ 2) X /
            (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2))) *
          ((adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ := by ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) *
          ((adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ :=
          mul_le_mul_of_nonneg_right (h4div.trans hMr_le) (by positivity)
  have hK_pow_inv :
      ((adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ ≤
        (X : ℝ) ^
          (-((((adaptiveIndexOf Tseq X) ^ 2 - 2 : ℕ) : ℝ) /
            (adaptiveIndexOf Tseq X : ℝ))) := by
    have hpow_ge :
        ((X : ℝ) ^ (1 / (adaptiveIndexOf Tseq X : ℝ))) ^
          ((adaptiveIndexOf Tseq X) ^ 2 - 2) ≤
        (adaptiveCutoffOf Tseq X : ℝ) ^ ((adaptiveIndexOf Tseq X) ^ 2 - 2) :=
      pow_le_pow_left₀ (by positivity) hK_ge_rpow _
    have hinv := inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hX_pos _) _) hpow_ge
    refine hinv.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast _ ((adaptiveIndexOf Tseq X) ^ 2 - 2),
      ← Real.rpow_mul hX_pos.le, ← Real.rpow_neg hX_pos.le]
    congr 1
    ring
  have hexp_le :
      (1 / 4 : ℝ) -
        ((((adaptiveIndexOf Tseq X) ^ 2 - 2 : ℕ) : ℝ) /
          (adaptiveIndexOf Tseq X : ℝ)) ≤ -B := by
    have hm_pos : (0 : ℝ) < (adaptiveIndexOf Tseq X : ℝ) := by positivity
    have hr2_cast :
        (((adaptiveIndexOf Tseq X) ^ 2 - 2 : ℕ) : ℝ) =
          (adaptiveIndexOf Tseq X : ℝ) ^ 2 - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ (adaptiveIndexOf Tseq X) ^ 2)]
      push_cast
      rfl
    rw [hr2_cast, sub_div, sq, mul_div_cancel_right₀ _ hm_pos.ne']
    have h2m_le1 : 2 / (adaptiveIndexOf Tseq X : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      exact_mod_cast hm_ge2
    have hm_ge_B2 : B + 2 ≤ (adaptiveIndexOf Tseq X : ℝ) := by
      have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      have h2 : Nat.ceil B + 2 ≤ adaptiveIndexOf Tseq X :=
        (le_max_right 2 _).trans hm_ge_m0
      have h2R : ((Nat.ceil B + 2 : ℕ) : ℝ) ≤ (adaptiveIndexOf Tseq X : ℝ) := by
        exact_mod_cast h2
      push_cast at h2R
      linarith
    linarith
  calc
    (∑' n : ℤ, if (adaptiveCutoffOf Tseq X : ℝ) < |(n : ℝ)| then ‖c n‖ else 0)
      ≤ 4 * ((M ((adaptiveIndexOf Tseq X) ^ 2) X /
          (2 * Real.pi) ^ ((adaptiveIndexOf Tseq X) ^ 2)) *
        ((adaptiveCutoffOf Tseq X : ℝ) ^
          ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹) := htsum_le
    _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) *
          ((adaptiveCutoffOf Tseq X : ℝ) ^
            ((adaptiveIndexOf Tseq X) ^ 2 - 2))⁻¹ := h4scale_le
    _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) *
          (X : ℝ) ^
            (-((((adaptiveIndexOf Tseq X) ^ 2 - 2 : ℕ) : ℝ) /
              (adaptiveIndexOf Tseq X : ℝ))) :=
        mul_le_mul_of_nonneg_left hK_pow_inv (by positivity)
    _ = (X : ℝ) ^
          ((1 / 4 : ℝ) -
            ((((adaptiveIndexOf Tseq X) ^ 2 - 2 : ℕ) : ℝ) /
              (adaptiveIndexOf Tseq X : ℝ))) := by
        rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
    _ ≤ (X : ℝ) ^ (-B) := Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le

/-- **Adaptive Diagonal Subpower Fourier Cutoff Theorem:**
given any nonnegative derivative-norm profile `M : ℕ → ℕ → ℝ` such that for each fixed `j : ℕ`
eventually `M(j, X) ≤ X^(1 / 4)`, there exists an integer cutoff sequence `K_* : ℕ → ℕ` tending to
`∞` with `log K_*(X) / log X → 0` that controls both the global `ℓ¹` Fourier norm and arbitrary
polynomial tail decay `X^(-B)` uniformly across all sequences matching profile `M`. -/
theorem exists_adaptive_subpower_fourier_cutoff
    {M : ℕ → ℕ → ℝ} (hM_nn : ∀ j X : ℕ, 0 ≤ M j X)
    (hM_ev : ∀ j : ℕ, ∀ᶠ X : ℕ in atTop, M j X ≤ (X : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ Kstar : ℕ → ℕ,
      Tendsto Kstar atTop atTop ∧
      Tendsto (fun X : ℕ => Real.log (Kstar X : ℝ) / Real.log (X : ℝ)) atTop (𝓝 0) ∧
      (∀ (X : ℕ) (c : ℤ → ℂ),
        ‖c 0‖ ≤ M 0 X →
        (∀ (r : ℕ) (n : ℤ), n ≠ 0 → ‖c n‖ ≤ M r X / (2 * Real.pi * |(n : ℝ)|) ^ r) →
        Summable (fun n : ℤ => ‖c n‖) ∧ (∑' n : ℤ, ‖c n‖) ≤ M 0 X + M 2 X) ∧
      (∀ B : ℝ, 0 < B →
        ∀ᶠ X : ℕ in atTop, ∀ c : ℤ → ℂ,
          (∀ (r : ℕ) (n : ℤ), n ≠ 0 → ‖c n‖ ≤ M r X / (2 * Real.pi * |(n : ℝ)|) ^ r) →
          (∑' n : ℤ, if (Kstar X : ℝ) < |(n : ℝ)| then ‖c n‖ else 0) ≤ (X : ℝ) ^ (-B)) := by
  have hrec_ev : ∀ N : ℕ, ∀ᶠ X : ℕ in atTop, ∀ j ≤ N, M j X ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    intro N
    induction N with
    | zero =>
      filter_upwards [hM_ev 0] with X hX j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact hX
    | succ k ih =>
      filter_upwards [ih, hM_ev (k + 1)] with X h1 h2 j hj
      rcases Nat.of_le_succ hj with hle | rfl
      · exact h1 j hle
      · exact h2
  choose Tseq hT using fun m : ℕ => eventually_atTop.mp (hrec_ev (m ^ 2))
  exact ⟨adaptiveCutoffOf Tseq,
    adaptiveCutoffOf_tendsto_atTop Tseq,
    adaptiveCutoffOf_log_div_tendsto_zero Tseq,
    fun X c hc0 hcr => fourier_l1_norm_le_profile (hM_nn 2 X) c hc0 (hcr 2),
    fun B _ => eventually_atTop.mpr
      ⟨adaptiveThresholdSeq Tseq (max 2 (Nat.ceil B + 2)),
        fun X hX c hcr => adaptiveCutoffOf_tail_pointwise_le hM_nn Tseq hT hX c hcr⟩⟩

#print axioms prescribed_subpower_cutoff_counterexample
#print axioms norm_unitPeriodFourierCoeff_le_iteratedDeriv_bound
#print axioms exists_adaptive_subpower_fourier_cutoff

end
end GaloisForLFunctions.Goldbach.Parity
