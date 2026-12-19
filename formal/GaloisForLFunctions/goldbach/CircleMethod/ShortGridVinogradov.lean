import GaloisForLFunctions.goldbach.CircleMethod.ShortGridNumerators
import GaloisForLFunctions.goldbach.CircleMethod.ShortGridScale

/-!
# Large denominators on the short Goldbach grid

Use Vinogradov at both endpoints of each translated prefix. The two
constraints on the denominator pay for the same saving, even at the
extreme ends of the Dirichlet approximation range.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Filter Finset ArithmeticFunction
open GaloisForLFunctions.LogarithmicChowla GaloisForLFunctions.PrimeExponentialSums
open Intervals
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- Denominator above which Vinogradov supplies the required saving. -/
def transition (X : ℕ) : ℝ := (X : ℝ) ^ (1250805 / 10000000 : ℝ)

private def saving (X : ℕ) : ℝ := (X : ℝ) ^ (625402 / 10000000 : ℝ)
private def splitAt (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 5 : ℝ)⌋₊

/-- Endpoint scale before absorbing constant factors. -/
def largeError (X : ℕ) : ℝ := (X : ℝ) ^ (9374598 / 10000000 : ℝ)

theorem radius_le_transition {X : ℕ} (hx : 1 ≤ X) : radius X ≤ transition X :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)

theorem transition_identity {X : ℕ} (hx : 1 ≤ X) :
    gap X / radius X * transition X = X := by
  have h : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  rw [gap, radius, transition, ← Real.rpow_sub h, ← Real.rpow_add h]
  norm_num

private theorem eventually_split :
    ∀ᶠ X : ℕ in atTop, 2 ≤ splitAt X ∧ 3 * (splitAt X : ℝ) ^ 4 ≤ X ∧
      115200 * saving X ^ 2 * Real.log X ^ 8 ≤ splitAt X := by
  filter_upwards [eventually_pow_ge 4 (by norm_num : (0 : ℝ) < 1 / 5),
    eventually_scale (by norm_num : (0 : ℝ) < 3) (by norm_num : (4 / 5 : ℝ) < 1),
    eventually_absorb (by norm_num : (0 : ℝ) < 230400)
      (by norm_num : (1250804 / 10000000 : ℝ) < 1 / 5) 8] with X hx h4 h8
  have hf : (X : ℝ) ^ (1 / 5 : ℝ) < (splitAt X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : saving X ^ 2 = (X : ℝ) ^ (1250804 / 10000000 : ℝ) := by
    rw [saving, ← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  rw [Real.rpow_one] at h4
  rw [← hs] at h8
  refine ⟨by exact_mod_cast (show (2 : ℝ) ≤ splitAt X by linarith only [hx, hf]), ?_,
    by linarith only [hx, hf, h8]⟩
  have hu : (splitAt X : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 4)
    (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X),
    show (1 / 5 : ℝ) * ↑(4 : ℕ) = 4 / 5 by norm_num]
  exact h4

private theorem eventually_saving :
    ∀ᶠ X : ℕ in atTop, 3 * saving X ^ 2 * Real.log X ^ 12 ≤ transition X := by
  filter_upwards [eventually_absorb (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (1250804 / 10000000 : ℝ) < 1250805 / 10000000) 12] with X h
  rw [saving, ← Real.rpow_mul_natCast (Nat.cast_nonneg X),
    show (625402 / 10000000 : ℝ) * ↑(2 : ℕ) = 1250804 / 10000000 by norm_num]
  exact h

/-- Vinogradov in the full upper part of the approximating range, uniformly
over prefix endpoints in `[X/3,X]`. -/
private theorem eventually_vinogradov :
    ∀ᶠ X : ℕ in atTop, ∀ {q t : ℕ}, transition X ≤ q → (q : ℝ) ≤ width X / radius X →
      X ≤ 3 * t → t ≤ X → vinogradovBound q (splitAt X) t ≤ largeError X := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_log_nat.eventually_ge_atTop 20)
  filter_upwards [eventually_ge_atTop (3 * T + 9), eventually_split, eventually_saving]
    with X hx hu hs
  intro q t hq hq' ht ht'
  have h1 : 1 ≤ X := by omega
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast h1
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans_le hx'
  have hv := radius_pos h1
  have hr : (X : ℝ) ≤ 3 * t := by exact_mod_cast ht
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (show 0 < t by omega)) (Nat.cast_le.mpr ht')
  have hsm : 3 * (saving X ^ 2 * Real.log t ^ 12) ≤ transition X := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_natCast_nonneg t) hlog 12) (by positivity)).trans hs
  have hq₂ : (q : ℝ) * (saving X ^ 2 * Real.log t ^ 12) ≤ t := by
    have hb := mul_le_mul (hq'.trans (div_le_div_of_nonneg_right (width_le X) hv.le))
      hsm (by positivity) (div_nonneg (gap_nonneg X) hv.le)
    rw [transition_identity h1] at hb
    linarith only [hb, hr]
  have hU := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg t)
    hlog 8) (show 0 ≤ 115200 * saving X ^ 2 by positivity)).trans hu.2.2
  have hq₁ : saving X ^ 2 * Real.log t ^ 12 ≤ (q : ℝ) := by
    linarith only [hsm, hq, Nat.cast_nonneg (α := ℝ) q]
  have hm : 1 ≤ saving X := Real.one_le_rpow hx' (by norm_num)
  refine (vinogradovBound_le_general (hT t (by omega)) hm hu.1
    (by linarith only [hu.2.1, hr]) hU hq₁ hq₂).trans ?_
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht') (zero_le_one.trans hm)).trans_eq ?_
  rw [saving, largeError, show (9374598 / 10000000 : ℝ) = 1 - 625402 / 10000000 by norm_num,
    Real.rpow_sub hx0, Real.rpow_one]

private def mangoldt (q a n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) * ex ((a : ℝ) / q) ^ n

private theorem norm_mangoldt (q a n : ℕ) : ‖mangoldt q a n‖ ≤ vonMangoldt n := by
  rw [mangoldt, norm_mul, norm_pow, norm_ex, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg]

private theorem rational_sum {A B : ℕ} (hab : A ≤ B) (q a : ℕ) :
    ∑ p ∈ Ioc A B, rational q a p =
      (∑ n ∈ Icc 1 B, mangoldt q a n) - (∑ n ∈ Icc 1 A, mangoldt q a n) -
      ∑ n ∈ (Ioc A B).filter (fun n => ¬ n.Prime), mangoldt q a n := by
  rw [← sum_Ioc_eq_sub_Icc _ hab,
    ← sum_filter_add_sum_filter_not (Ioc A B) Nat.Prime (mangoldt q a), add_sub_cancel_right,
    sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [rational, prime, ite_mul, zero_mul]
  by_cases hp : p.Prime
  · rw [if_pos hp, if_pos hp, mangoldt, vonMangoldt_apply_prime hp,
      ← ex_nat_mul, ← mul_div_assoc, mul_comm (p : ℝ)]
  · rw [if_neg hp, if_neg hp]

theorem eventually_large_prefix :
    ∀ᶠ X : ℕ in atTop, ∀ {q a A B : ℕ}, 0 < q → a.Coprime q →
      transition X ≤ q → (q : ℝ) ≤ width X / radius X →
      X ≤ 3 * A → A ≤ B → B ≤ X →
      ‖∑ p ∈ Ioc A B, rational q a p‖ ≤ 3 * largeError X := by
  filter_upwards [eventually_ge_atTop 9, eventually_vinogradov, eventually_nonprime,
    eventually_split] with X hx hv hp hu
  intro q a A B hq ha hlow hhigh hA hab hb
  have hζ : IsPrimitiveRoot (ex ((a : ℝ) / q)) q := by
    have h := Complex.isPrimitiveRoot_exp_of_coprime a q hq.ne' ha
    rw [ex, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact h
  have hend (t : ℕ) (ht : A ≤ t) (ht' : t ≤ X) :
      ‖∑ n ∈ Icc 1 t, mangoldt q a n‖ ≤ largeError X := by
    have h2 : 1 ≤ splitAt X := (by norm_num : 1 ≤ 2).trans hu.1
    exact (norm_sum_vonMangoldt_pow_le hq hζ h2 (show 3 ≤ t by omega)).trans
      (hv hlow hhigh (by omega) ht')
  have hn := (nonprime_bound (A := A) (by omega : 1 ≤ X) hb (norm_mangoldt q a)).trans hp
  have he : err X ≤ largeError X :=
    Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  rw [rational_sum hab]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hend B hab hb) (hend A le_rfl (hab.trans hb)))) hn).trans ?_)
  linarith only [he, err_nonneg X]

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
