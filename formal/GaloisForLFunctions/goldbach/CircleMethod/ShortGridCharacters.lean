import GaloisForLFunctions.goldbach.CircleMethod.IntervalMeanSquare
import GaloisForLFunctions.goldbach.OddCharacters.Stage2LiLiuContour
import GaloisForLFunctions.HTGeometry.SmoothWeightSharpMellin
import GaloisForLFunctions.HTGeometry.SmoothWeightShift
import GaloisForLFunctions.RHTower.Sieve.VonMangoldtPerron
import GaloisForLFunctions.MatomakiRadziwill.TwistedChebyshevContour

/-!
# Uniform prime character sums on the short Goldbach grid

A smooth cutoff with transition width one gives the sharp sum at every
integer endpoint. Moving Perron's line to just right of 139987/160000
retains the strip exponent up to a small power, uniformly in the modulus.
The character need not be primitive.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Finset Filter MeasureTheory ArithmeticFunction
open GaloisForLFunctions.HTGeometry GaloisForLFunctions.MatomakiRadziwill
open GaloisForLFunctions.PrimeExponentialSums
open RHTower.Sieve OddCharacters
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- Absorb constants and logarithms into a strict increase of exponent. -/
theorem eventually_absorb {C a b : ℝ} (hC : 0 < C) (h : a < b) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ a * Real.log X ^ k ≤ (X : ℝ) ^ b := by
  filter_upwards [Intervals.eventually_log_pow_le k (sub_pos.mpr h) (inv_pos.mpr hC),
    eventually_ge_atTop 1] with X hlog hX
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  calc
    _ ≤ C * (X : ℝ) ^ a * (C⁻¹ * (X : ℝ) ^ (b - a)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = C * C⁻¹ * ((X : ℝ) ^ a * (X : ℝ) ^ (b - a)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hC.ne', one_mul, ← Real.rpow_add hx, add_sub_cancel]

theorem eventually_scale {C a b : ℝ} (hC : 0 < C) (h : a < b) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ a ≤ (X : ℝ) ^ b := by
  simpa only [pow_zero, mul_one] using eventually_absorb hC h 0

private def line : ℝ := 8749188 / 10000000
private def growth : ℝ := 1 / 50000000
private theorem line_pos : 0 < line := by norm_num [line]
private theorem line_le : line ≤ 2 := by norm_num [line]
private theorem growth_pos : 0 < growth := by norm_num [growth]

private def twist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -logDeriv χ.LFunction s

private theorem twist_diff {n : ℕ} {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (twist χ) (HTGeometry.verticalStrip line 2) := by
  intro s hs
  have hw := lt_of_lt_of_le (show 139987 / 160000 < line by norm_num [line]) hs.1
  exact (stage2_logDeriv_analyticAt stage2DirichletZeroFree_unconditional hχ hw).neg
    |>.differentiableAt.differentiableWithinAt

private theorem strip_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {X n : ℕ}, n + 1 ≤ X →
      ∀ {χ : DirichletCharacter ℂ (n + 1)}, χ ≠ 1 → ∀ s ∈ HTGeometry.verticalStrip line 2,
        ‖twist χ s‖ ≤ K * (X : ℝ) ^ growth * (2 + |s.im|) ^ growth := by
  let L := RHTower.pfConst * 2 ^ growth / growth
  have ha := growth_pos
  have hp := RHTower.pfConst_pos
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L + 4 * (8 + L) / (line - 139987 / 160000),
    add_pos hL (div_pos (by positivity) (by norm_num [line])), ?_⟩
  intro X n hn χ hχ s hs
  have hl : 139987 / 160000 < line := by norm_num [line]
  let y := 2 + |s.im|
  have hy : 1 ≤ y := by unfold y; linarith only [abs_nonneg s.im]
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hn' : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.mpr hn
  let w := (X : ℝ) ^ growth * y ^ growth
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hx ha.le) (Real.one_le_rpow hy ha.le)
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hlog : RHTower.pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3)) ≤ L * w := by
    have harg : ((n + 1 : ℕ) : ℝ) * (|s.im| + 3) ≤ 2 * (X * y) := by
      rw [mul_left_comm]
      exact mul_le_mul hn' (by unfold y; linarith only [abs_nonneg s.im])
        (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left ((Real.log_le_rpow_div (by positivity) ha).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) harg ha.le) ha.le))
      hp.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (Nat.cast_nonneg X) (by positivity)]
    unfold L w
    ring
  rw [twist, norm_neg]
  refine (stage2_norm_logDeriv_le stage2DirichletZeroFree_unconditional hχ
    (hl.trans_le hs.1) hs.2).trans ?_
  rw [mul_assoc, add_mul]
  refine add_le_add hlog ?_
  have hnum : 8 + RHTower.pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3)) ≤ (8 + L) * w := by
    rw [add_mul]
    exact add_le_add (by linarith only [hw]) hlog
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num))
    (sub_nonneg.mpr (hl.le.trans hs.1))).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hl)
    (sub_le_sub_right hs.1 _)).trans_eq (by unfold w y; ring)

private theorem sharp_sum (v : ℕ → ℂ) (hv : v 0 = 0) (t : ℕ) :
    (∑' n : ℕ, v n * (smoothWeight t 1 n : ℂ)) = ∑ n ∈ Ioc 0 t, v n := by
  rw [tsum_eq_sum (s := range (t + 1))]
  · have hsub : Ioc 0 t ⊆ range (t + 1) :=
      fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun n hn => ?_
      rw [smoothWeight_eq_one one_pos (Nat.cast_le.mpr (mem_Ioc.mp hn).2),
        Complex.ofReal_one, mul_one]
    · intro n hn hnot
      simp only [mem_Ioc, mem_range] at hn hnot
      rw [show n = 0 by omega, hv, zero_mul]
  · intro n hn
    simp only [mem_range, not_lt] at hn
    rw [smoothWeight_eq_zero one_pos (show (t : ℝ) + 1 ≤ n by exact_mod_cast hn),
      Complex.ofReal_zero, mul_zero]

/-- At an integer endpoint the smooth Perron integral has no transition error. -/
private theorem perron {n t : ℕ} (χ : DirichletCharacter ℂ (n + 1)) (ht : 0 < t) :
    (2 * Real.pi : ℝ) • (∑ m ∈ Ioc 0 t, twistedVM χ 0 m) =
      ∫ y : ℝ, twist χ ((↑(2 : ℝ) : ℂ) + y * Complex.I) *
        mellin (fun x : ℝ => (smoothWeight t 1 x : ℂ))
          ((↑(2 : ℝ) : ℂ) + y * Complex.I) := by
  have hsum : Summable fun m : ℕ => ‖twistedVM χ 0 m‖ * (m : ℝ) ^ (-(2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun m => mul_le_mul_of_nonneg_right (norm_twistedVM_le χ 0 m) (by positivity))
      (RHTower.Sieve.summable_vonMangoldt_rpow (by norm_num))
  rw [← sharp_sum _ (twistedVM_zero χ 0),
    tsum_mul_smoothWeight_eq_integral_summable (twistedVM_zero χ 0) (Nat.cast_pos.mpr ht)
      one_pos (by norm_num) hsum]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hs : 1 < ((↑(2 : ℝ) : ℂ) + y * Complex.I).re := by norm_num
  dsimp only
  rw [tsum_twistedVM_cpow χ 0 hs]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, twist]

private def integralPower : ℝ := line + 2 * growth

/-- The window factor from fractional Mellin decay costs only the power
`2 * growth`, even at unit transition width. -/
private theorem integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n t : ℕ} {χ : DirichletCharacter ℂ (n + 1)}, χ ≠ 1 →
      0 < t → ∀ {K : ℝ}, 0 ≤ K →
      (∀ s ∈ HTGeometry.verticalStrip line 2, ‖twist χ s‖ ≤ K * (2 + |s.im|) ^ growth) →
      ‖∑ m ∈ Ioc 0 t, twistedVM χ 0 m‖ ≤ C * K * ((t : ℝ) + 1) ^ integralPower := by
  obtain ⟨C₀, C₁, h₀, h₁, hmass⟩ :=
    exists_integral_norm_mul_mellin_smoothWeight_fractional_bound
  let b := 2 * growth
  let P := C₀ ^ (1 - b) * C₁ ^ b
  have h₀' : 0 < C₀ := zero_lt_one.trans_le h₀
  have h₁' : 0 < C₁ := zero_lt_one.trans_le h₁
  have hP : 0 < P := by unfold P; positivity
  have ha := growth_pos
  have hc := line_pos
  have hab : growth < b := by unfold b; linarith only [ha]
  have hg := sub_pos.mpr hab
  refine ⟨2 * 3 ^ growth * (1 / line) + 2 * 3 ^ growth * P * (1 / (b - growth)),
    by positivity, ?_⟩
  intro n t χ hχ ht K hK hstrip
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hd := twist_diff hχ
  have hline (y : ℝ) : ‖twist χ ((line : ℂ) + y * Complex.I)‖ ≤ K * (2 + |y|) ^ growth := by
    simpa using hstrip _ (line_mem_verticalStrip le_rfl line_le y)
  have hi := integrable_mul_mellin_smoothWeight_line ht' one_pos hc hd.continuousOn
    hK ha.le hstrip le_rfl line_le
  have hm := hmass t 1 line growth b K ht' one_pos hc ha.le hab
    (by norm_num [b, growth]) hK (twist χ) hline hi
  have he := perron χ ht
  rw [integral_mul_mellin_smoothWeight_shift ht' one_pos hc line_le hd hK ha.le hstrip] at he
  have he' := congrArg norm he
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at he'
  refine (le_mul_of_one_le_left (norm_nonneg _)
    (show 1 ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])).trans ?_
  rw [he']
  refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
  have hw : 1 ≤ ((t : ℝ) + 1) ^ b :=
    Real.one_le_rpow (by linarith only [ht']) (ha.le.trans hab.le)
  rw [div_one, show integralPower = line + b by rfl, Real.rpow_add (by positivity)]
  refine (add_le_add (le_mul_of_one_le_right (by positivity) hw) le_rfl).trans_eq ?_
  unfold P
  ring

/-- Uniform error scale for residue and character sums. -/
def err (X : ℕ) : ℝ := (X : ℝ) ^ (874919 / 1000000 : ℝ)

theorem err_nonneg (X : ℕ) : 0 ≤ err X := by unfold err; positivity

private theorem eventually_twist :
    ∀ᶠ X : ℕ in atTop, ∀ {n t : ℕ}, n + 1 ≤ X → 0 < t → t < X →
      ∀ {χ : DirichletCharacter ℂ (n + 1)}, χ ≠ 1 →
        ‖∑ m ∈ Ioc 0 t, twistedVM χ 0 m‖ ≤ err X / 4 := by
  obtain ⟨K, hK, hstrip⟩ := strip_bound
  obtain ⟨C, hC, hCbd⟩ := integral_bound
  have ha := growth_pos
  have hc := line_pos
  have hpow : growth + integralPower < (874919 / 1000000 : ℝ) := by
    norm_num [integralPower, line, growth]
  filter_upwards [eventually_scale (show 0 < 4 * (C * K) by positivity) hpow]
    with X hX
  intro n t hn ht htx χ hχ
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (ht.trans htx)
  have ht1 : (t : ℝ) + 1 ≤ X := by exact_mod_cast (show t + 1 ≤ X by omega)
  have hh := hCbd hχ ht (show 0 ≤ K * (X : ℝ) ^ growth by positivity) (hstrip hn hχ)
  refine hh.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht1
    (by unfold integralPower; positivity)) (by positivity)).trans ?_)
  rw [Real.rpow_add hx] at hX
  unfold err
  linarith only [hX]

/-- Proper prime powers on any subinterval of `(0,X]`. -/
theorem nonprime_bound {X A B : ℕ} (hx : 1 ≤ X) (hb : B ≤ X) {w : ℕ → ℂ}
    (hw : ∀ n : ℕ, ‖w n‖ ≤ vonMangoldt n) :
    ‖∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime), w n‖ ≤
      2 * Real.sqrt X * Real.log X := by
  calc
    _ ≤ ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime), vonMangoldt n :=
      (norm_sum_le _ _).trans (sum_le_sum fun n _ => hw n)
    _ ≤ ∑ n ∈ (Ioc 0 X).filter (fun n => ¬ n.Prime), vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le A) hb))
        (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := by
      rw [sum_vonMangoldt_not_prime_eq]
      exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hx)

theorem eventually_nonprime :
    ∀ᶠ X : ℕ in atTop, 2 * Real.sqrt X * Real.log X ≤ err X / 2 := by
  filter_upwards [eventually_absorb (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (1 : ℝ) / 2 < 874919 / 1000000) 1] with X h
  rw [Real.sqrt_eq_rpow]
  rw [pow_one] at h
  unfold err
  linarith only [h]

private theorem eventually_nonprincipal :
    ∀ᶠ X : ℕ in atTop, ∀ {n A B : ℕ}, n + 1 ≤ A → A ≤ B → B < X →
      ∀ {χ : DirichletCharacter ℂ (n + 1)}, χ ≠ 1 →
        ‖∑ p ∈ (Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * χ p‖ ≤ err X := by
  filter_upwards [eventually_twist, eventually_nonprime] with X ht hp
  intro n A B hn hab hb χ hχ
  have hq : n + 1 ≤ X := by omega
  have h₁ := ht hq (by omega) hb hχ
  have h₂ := ht hq (by omega) (hab.trans_lt hb) hχ
  have h₃ := (nonprime_bound (A := A) (by omega : 1 ≤ X) hb.le (w := twistedVM χ 0)
    (fun m => by
      simpa only [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg] using
        norm_twistedVM_le χ 0 m)).trans hp
  have he : ∑ p ∈ (Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * χ p =
      (∑ m ∈ Ioc 0 B, twistedVM χ 0 m) - (∑ m ∈ Ioc 0 A, twistedVM χ 0 m) -
      ∑ m ∈ (Ioc A B).filter (fun m => ¬ m.Prime), twistedVM χ 0 m := by
    rw [← sum_Ioc_consecutive _ (Nat.zero_le A) hab, add_sub_cancel_left,
      ← sum_filter_add_sum_filter_not (Ioc A B) Nat.Prime (twistedVM χ 0),
      add_sub_cancel_right]
    exact sum_congr rfl fun p h => by
      simp only [twistedVM, Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero,
        mul_one, vonMangoldt_apply_prime (mem_filter.mp h).2]
      exact mul_comm _ _
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by ring)

private theorem eventually_theta :
    ∀ᶠ X : ℕ in atTop, ∀ {t : ℕ}, 4294967296 ≤ t → t ≤ X →
      |Chebyshev.theta t - (t : ℝ)| ≤ err X / 2 := by
  let D := 802 * (RHTower.xiLineTwoLogDerivConstant + 2)
  have hc := RHTower.xiLineTwoLogDerivConstant_nonneg
  have hd : 0 < D := by unfold D; positivity
  have h := eventually_absorb (show 0 < 2 * D by positivity)
    (show MajorArcs.stage2Exponent < 874919 / 1000000 by norm_num [MajorArcs.stage2Exponent]) 2
  filter_upwards [h] with X hX
  intro t ht htx
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_le_log ht' (Nat.cast_le.mpr htx)
  have he := Real.rpow_le_rpow ht'.le (Nat.cast_le.mpr htx)
    (show 0 ≤ MajorArcs.stage2Exponent by norm_num [MajorArcs.stage2Exponent])
  refine (MajorArcs.abs_chebyshevTheta_sub_le_stage2 (by exact_mod_cast ht :
    (4294967296 : ℝ) ≤ t)).trans ?_
  calc
    _ ≤ D * (X : ℝ) ^ MajorArcs.stage2Exponent * Real.log X ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
        (pow_le_pow_left₀ (Real.log_natCast_nonneg t) hl 2) (sq_nonneg _) (by positivity)
    _ ≤ _ := by unfold err; linarith only [hX]

theorem prime_unit {q A B p : ℕ} (hq : 0 < q) (hqa : q ≤ A)
    (hp : p ∈ (Ioc A B).filter Nat.Prime) : IsUnit (p : ZMod q) := by
  obtain ⟨hp, hprime⟩ := mem_filter.mp hp
  exact (ZMod.isUnit_iff_coprime p q).mpr
    (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (hqa.trans_lt (mem_Ioc.mp hp).1)))

private theorem principal_sum {q A B : ℕ} (hq : 0 < q) (hqa : q ≤ A) (hab : A ≤ B) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime, (Real.log p : ℂ) *
      (1 : DirichletCharacter ℂ q) p) - ((B - A : ℕ) : ℂ) =
        ((Chebyshev.theta B - (B : ℝ) - (Chebyshev.theta A - (A : ℝ)) : ℝ) : ℂ) := by
  have ht : ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p =
      Chebyshev.theta B - Chebyshev.theta A := by
    rw [sum_filter, sum_Ioc_primeLog_eq hab]
  have he : ∀ p ∈ (Ioc A B).filter Nat.Prime,
      (Real.log p : ℂ) * (1 : DirichletCharacter ℂ q) p = (Real.log p : ℂ) :=
    fun _ hp => by rw [MulChar.one_apply (prime_unit hq hqa hp), mul_one]
  rw [sum_congr rfl he, ← Complex.ofReal_sum, ht, Nat.cast_sub hab]
  push_cast
  ring

/-- All character coefficients of the prime mass centered by uniform mass
on the units. The threshold is independent of the modulus and endpoints. -/
theorem eventually_character_error :
    ∀ᶠ X : ℕ in atTop, ∀ {n A B : ℕ}, n + 1 ≤ A → 4294967296 ≤ A → A ≤ B → B < X →
      ∀ χ : DirichletCharacter ℂ (n + 1),
        ‖(∑ p ∈ (Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * χ p) -
          (if χ = 1 then ((B - A : ℕ) : ℂ) else 0)‖ ≤ err X := by
  filter_upwards [eventually_nonprincipal, eventually_theta] with X hnp ht
  intro n A B hn ha hab hb χ
  by_cases hc : χ = 1
  · rw [if_pos hc, hc, principal_sum (Nat.succ_pos n) hn hab, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (ht (ha.trans hab) hb.le)
      (ht ha (hab.trans hb.le))).trans_eq (by ring))
  · rw [if_neg hc, sub_zero]
    exact hnp hn hab hb hc

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
