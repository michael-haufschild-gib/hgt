import GaloisForLFunctions.goldbach.CircleMethod.ShortGridMinor
import GaloisForLFunctions.goldbach.CircleMethod.ShortGridPairs

/-!
# Almost equal binary Goldbach with a seven-eighths exceptional set

All but `O(X^(7/8 - 10⁻⁷))` even targets `4 ≤ M ≤ X` have at least
`M^(1-1/25000) / (2 log² M)` distinct representations `M = p + q`
with `p < q` prime and `q - p ≤ M^(1-1/25000)`.

The stronger count keeps the singular series. Each grid treats the last
thousandth of a prime window. Charge each local estimate to the decrease
of `X^(7/8 - 10⁻⁷)` across the block.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Filter Finset Intervals LiLiu
open GaloisForLFunctions.LogarithmicChowla

noncomputable section
set_option autoImplicit false

private theorem split_coefficient (X m : ℕ) :
    coeff (5 * width X) m (fun r => signal (shift X) (width X) r ^ 2) =
      project (width X) m (major (width X) (level X) (radius X)) (signal (shift X) (width X)) +
        coeff (5 * width X) m (minorSquare X) := by
  let H := width X
  let S := major H (level X) (radius X)
  have hs : (range (5 * H)).filter (· ∈ S) = S := by
    ext r
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨major_subset _ _ _ h, h⟩⟩
  let f := fun r => signal (shift X) H r ^ 2 * ex (-((m : ℝ) * r / (5 * H : ℕ)))
  have he : ∑ r ∈ range (5 * H), f r = (∑ r ∈ S, f r) +
      ∑ r ∈ range (5 * H), minorSquare X r * ex (-((m : ℝ) * r / (5 * H : ℕ))) := by
    rw [← sum_filter_add_sum_filter_not _ (· ∈ S) f, hs, sum_filter]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ S
    · rw [if_neg (not_not.mpr hr), minorSquare, if_pos hr, zero_mul]
    · rw [if_pos hr, minorSquare, if_neg hr]
  unfold coeff project
  rw [← mul_add]
  exact congrArg ((1 / ((5 * H : ℕ) : ℂ)) * ·) he

private theorem weighted_lower {X m : ℕ} (hm : m < 5 * width X)
    (hmajor : 995 / 1000 * (width X : ℝ) * singularSeries (m + 2 * shift X) ≤
      (project (width X) m (major (width X) (level X) (radius X))
        (signal (shift X) (width X))).re)
    (hbad : m ∉ badTargets X) (hd : 1 ≤ singularSeries (m + 2 * shift X)) :
    994 / 1000 * (width X : ℝ) * singularSeries (m + 2 * shift X) ≤
      (coeff (5 * width X) m (fun r => signal (shift X) (width X) r ^ 2)).re := by
  have h : -(width X : ℝ) / 1000 ≤ (coeff (5 * width X) m (minorSquare X)).re :=
    le_of_not_gt (fun ht => hbad (mem_filter.mpr ⟨mem_range.mpr hm, ht⟩))
  rw [split_coefficient, Complex.add_re]
  linarith only [hmajor, h, le_mul_of_one_le_right (Nat.cast_nonneg (width X)) hd]

/-- Immediately below `X` the same interval fits inside every target's gap. -/
private theorem width_le_gap {M X : ℕ} (hm : 1 ≤ M) (hmx : M ≤ X)
    (hnear : 9 * X ≤ 10 * M) : (width X : ℝ) ≤ gap M := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (hm.trans hmx)
  have h1 (n : ℕ) (hn : 1 ≤ n) : gap n * (n : ℝ) ^ (1 / 25000 : ℝ) = n := by
    rw [gap, ← Real.rpow_add (Nat.cast_pos.mpr hn), sub_add_cancel, Real.rpow_one]
  have h9 : 9 * (X : ℝ) ≤ 10 * M := by exact_mod_cast hnear
  refine (width_upper X).trans ?_
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx (1 / 25000 : ℝ))
  rw [mul_assoc, h1 X (hm.trans hmx)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr hmx) (by norm_num)) (gap_nonneg M))
  rw [h1 M hm]
  linarith only [h9]

private theorem eventually_log_small :
    ∀ᶠ X : ℕ in atTop, Real.log X ^ 2 ≤ (width X : ℝ) / 1000 := by
  filter_upwards [eventually_width, eventually_log_pow_le 2
    (show (0 : ℝ) < 1 - 1 / 25000 by norm_num) (show (0 : ℝ) < 1 / 2000 by norm_num)]
    with X hw hl
  change _ ≤ 1 / 2000 * gap X at hl
  linarith only [hw.1, hl, gap_nonneg X]

private theorem eventually_count :
    ∀ᶠ X : ℕ in atTop, ∀ {M : ℕ}, X - width X / 1000 < M → M ≤ X → Even M →
      M - 2 * shift X ∉ badTargets X →
      4 * singularSeries M * gap M / (9 * Real.log M ^ 2) ≤ ((closePrimes M).card : ℝ) := by
  filter_upwards [eventually_width, eventually_long_window, eventually_major, eventually_log_small]
    with X hw hlong hmajor hl
  intro M hlo hhi he hgood
  have h1 : 2 ≤ M := by omega
  have hg := width_le_gap (by omega) hhi (by omega)
  let m := M - 2 * shift X
  have hm : m + 2 * shift X = M := by unfold m shift; omega
  have hm₁ : 3 * width X - width X / 1000 ≤ m := by unfold m shift; omega
  have hm₂ : m ≤ 3 * width X + 1 := by unfold m shift; omega
  have hm₃ : m < 5 * width X := by omega
  have hd : 1 ≤ singularSeries M := by linarith only [density_minimum he h1]
  have hs := weighted_lower hm₃
    (hmajor hm₁ hm₂ (by rwa [hm]) (hm.le.trans hhi)) hgood (by rwa [hm])
  have hu := hs.trans (full_coefficient_le (by omega) hm₃ (by omega) hm hg)
  rw [hm] at hu
  have hlog : 0 < Real.log M :=
    Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hb := (pow_le_pow_left₀ hlog.le
    (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hhi)) 2).trans hl
  rw [div_le_iff₀ (by positivity)]
  have hD := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (gap_mono hhi)
      (by norm_num : (0 : ℝ) ≤ 899 / 1000)).trans hlong.2) (zero_le_one.trans hd)
  have hW := le_mul_of_one_le_right (Nat.cast_nonneg (width X)) hd
  linarith only [hu, hb, hW, hD, mul_nonneg (gap_nonneg M) (zero_le_one.trans hd)]

private def exceptions (X : ℕ) : Finset ℕ :=
  (Icc 4 X).filter fun M => Even M ∧
    ((closePrimes M).card : ℝ) < 4 * singularSeries M * gap M / (9 * Real.log M ^ 2)

/-- Local bound throughout the terminal thousandth of a prime window. -/
theorem eventually_close_primes_terminal :
    ∀ᶠ X : ℕ in atTop,
      (((Ioc (X - width X / 1000) X).filter (fun M => Even M ∧
        ((closePrimes M).card : ℝ) < 4 * singularSeries M * gap M / (9 * Real.log M ^ 2))).card : ℝ) ≤
          (X : ℝ) ^ (8749599 / 10000000 : ℝ) := by
  filter_upwards [eventually_count, eventually_bad_targets, eventually_width] with X hc hb hw
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (fun M => M - 2 * shift X) ?_ ?_)) hb
  · intro M hm
    obtain ⟨hi, he, hlt⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
    by_contra hn
    exact hlt.not_ge (hc hlo hhi he hn)
  · intro i hi j hj h
    have hi' := (mem_Ioc.mp (mem_filter.mp hi).1).1
    have hj' := (mem_Ioc.mp (mem_filter.mp hj).1).1
    change i - 2 * shift X = j - 2 * shift X at h
    unfold shift at h
    omega

private theorem eventually_terminal :
    ∀ᶠ X : ℕ in atTop,
      ((exceptions X).card : ℝ) ≤ ((exceptions (X - width X / 1000)).card : ℝ) +
        (X : ℝ) ^ (8749599 / 10000000 : ℝ) := by
  filter_upwards [eventually_close_primes_terminal] with X h
  let Y := X - width X / 1000
  let T := (Ioc Y X).filter fun M => Even M ∧
    ((closePrimes M).card : ℝ) < 4 * singularSeries M * gap M / (9 * Real.log M ^ 2)
  have hs : exceptions X ⊆ exceptions Y ∪ T := by
    intro M hm
    obtain ⟨hi, he, hlt⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    rcases le_or_gt M Y with hmy | hmy
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hmy⟩, he, hlt⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmy, hhi⟩, he, hlt⟩))
  have hcard := (card_le_card hs).trans (card_union_le (exceptions Y) T)
  refine le_trans ?_ (add_le_add le_rfl h)
  exact_mod_cast hcard

/-- For `b = 0.8749999`, the inequality `x^(1-b)y^b ≤ √(xy)` gives a
lower bound on the drop of `x^b` without differentiating at the origin. -/
private theorem drop_power {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    x - y ≤ 2 * x ^ (1250001 / 10000000 : ℝ) *
      (x ^ (8749999 / 10000000 : ℝ) - y ^ (8749999 / 10000000 : ℝ)) := by
  have hx := hy.trans_le hxy
  have h₁ : x ^ (1250001 / 10000000 : ℝ) * x ^ (8749999 / 10000000 : ℝ) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  have h₂ : x ^ (1250001 / 10000000 : ℝ) * y ^ (8749999 / 10000000 : ℝ) ≤
      Real.sqrt x * Real.sqrt y := by
    rw [show (8749999 / 10000000 : ℝ) = 3749999 / 10000000 + 1 / 2 by norm_num,
      Real.rpow_add hy, ← mul_assoc, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy.le hxy (by norm_num : (0 : ℝ) ≤ 3749999 / 10000000))
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx]
    norm_num
  have hs := sq_nonneg (Real.sqrt x - Real.sqrt y)
  rw [sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at hs
  linarith only [hs, h₁, h₂]

private theorem eventually_drop :
    ∀ᶠ X : ℕ in atTop, X - width X / 1000 < X ∧
      (X : ℝ) ^ (8749599 / 10000000 : ℝ) ≤ 5000 * ((X : ℝ) ^ (8749999 / 10000000 : ℝ) -
        ((X - width X / 1000 : ℕ) : ℝ) ^ (8749999 / 10000000 : ℝ)) := by
  filter_upwards [eventually_width, eventually_long_window] with X hw hlong
  let Y := X - width X / 1000
  have hy : 1 ≤ Y := by unfold Y; omega
  have hyx : Y < X := by unfold Y; omega
  have h4 : (width X : ℝ) + 2000 * (Y : ℝ) ≤ 2000 * X := by
    exact_mod_cast (show width X + 2000 * Y ≤ 2000 * X by unfold Y; omega)
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (hy.trans hyx.le)
  have hd := drop_power (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr hyx.le)
  refine ⟨hyx, ?_⟩
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hx (1250001 / 10000000 : ℝ))
  rw [← Real.rpow_add hx,
    show (1250001 / 10000000 : ℝ) + 8749599 / 10000000 = 1 - 1 / 25000 by norm_num]
  change gap X ≤ (X : ℝ) ^ (1250001 / 10000000 : ℝ) *
    (5000 * ((X : ℝ) ^ (8749999 / 10000000 : ℝ) - (Y : ℝ) ^ (8749999 / 10000000 : ℝ)))
  linarith only [hd, h4, hw.1, gap_nonneg X]

/-- At most `O(X^(7/8 - 10⁻⁷))` even targets fail the quantitative almost-equal
pair bound. The two primes are distinct and each pair is counted once. -/
theorem exists_density_count_below_seven_eighths :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (((Icc 4 X).filter (fun M => Even M ∧
        ((closePrimes M).card : ℝ) < 4 * singularSeries M * (M : ℝ) ^ (1 - 1 / 25000 : ℝ) /
          (9 * Real.log M ^ 2))).card : ℝ) ≤ C * (X : ℝ) ^ (8749999 / 10000000 : ℝ) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_terminal.and eventually_drop)
  let C := (T : ℝ) + 5000
  have hc : 5000 ≤ C := by unfold C; linarith only [Nat.cast_nonneg (α := ℝ) T]
  have hc0 : 0 < C := by linarith only [hc]
  refine ⟨C, hc0, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    change ((exceptions X).card : ℝ) ≤ C * (X : ℝ) ^ (8749999 / 10000000 : ℝ)
    rcases Nat.eq_zero_or_pos X with rfl | hx
    · have hempty : exceptions 0 = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun M hm => ?_
        have := mem_Icc.mp (mem_filter.mp hm).1
        omega
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    by_cases hsmall : X < T
    · have hs : exceptions X ⊆ range T := by
        intro M hm
        exact mem_range.mpr (((mem_Icc.mp (mem_filter.mp hm).1).2).trans_lt hsmall)
      have hcard := card_le_card hs
      rw [card_range] at hcard
      have hx' : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X from hx)
      exact (Nat.cast_le.mpr hcard).trans ((show (T : ℝ) ≤ C by unfold C; linarith).trans
        (le_mul_of_one_le_right hc0.le (Real.one_le_rpow hx' (by norm_num))))
    obtain ⟨he, hyx, hd⟩ := hT X (le_of_not_gt hsmall)
    have hn := sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hyx.le) (by norm_num : (0 : ℝ) ≤ 8749999 / 10000000))
    have hb := hd.trans (mul_le_mul_of_nonneg_right hc hn)
    exact he.trans ((add_le_add (ih _ hyx) hb).trans_eq (by ring))

/-- The even singular-series minimum gives an absolute pair count with
constant `1/2` and the same exceptional exponent. -/
theorem exists_close_primes_below_seven_eighths :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (((Icc 4 X).filter (fun M => Even M ∧
        ((closePrimes M).card : ℝ) < (M : ℝ) ^ (1 - 1 / 25000 : ℝ) /
          (2 * Real.log M ^ 2))).card : ℝ) ≤ C * (X : ℝ) ^ (8749999 / 10000000 : ℝ) := by
  obtain ⟨C, hc, h⟩ := exists_density_count_below_seven_eighths
  refine ⟨C, hc, fun X => le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h X)⟩
  intro M hm
  obtain ⟨hi, he, hb⟩ := mem_filter.mp hm
  have hm4 := (mem_Icc.mp hi).1
  have hd := density_minimum he (by omega)
  have hl := Real.log_pos (show (1 : ℝ) < M by exact_mod_cast (show 1 < M by omega))
  refine mem_filter.mpr ⟨hi, he, hb.trans_le ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (gap_nonneg M) (sq_nonneg (Real.log M)))
  unfold gap at hx
  linarith only [hx]

/-- In particular, for all sufficiently large `X` the bound `X^(7/8)`
holds with leading constant one. -/
theorem eventually_close_primes_seven_eighths :
    ∀ᶠ X : ℕ in atTop,
      (((Icc 4 X).filter (fun M => Even M ∧
        ((closePrimes M).card : ℝ) < (M : ℝ) ^ (1 - 1 / 25000 : ℝ) /
          (2 * Real.log M ^ 2))).card : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
  obtain ⟨C, hc, h⟩ := exists_close_primes_below_seven_eighths
  filter_upwards [eventually_scale hc
    (by norm_num : (8749999 / 10000000 : ℝ) < 7 / 8)] with X hx
  exact (h X).trans hx

/-- The exceptional-set bound in the existential form of the almost-equal
binary Goldbach problem. -/
theorem exists_almost_equal_goldbach_below_seven_eighths :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      (((Icc 4 X).filter (fun M => Even M ∧ ¬ ∃ p q : ℕ,
        p.Prime ∧ q.Prime ∧ p < q ∧ p + q = M ∧
          ((q - p : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 - 1 / 25000 : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (8749999 / 10000000 : ℝ) := by
  obtain ⟨C, hc, h⟩ := exists_close_primes_below_seven_eighths
  refine ⟨C, hc, fun X => le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h X)⟩
  intro M hm
  obtain ⟨hi, he, hno⟩ := mem_filter.mp hm
  have hempty : closePrimes M = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hr, hp, hq, hlt, hgap⟩ := mem_filter.mp hp
    exact hno ⟨p, M - p, hp, hq, hlt, Nat.add_sub_of_le (mem_range.mp hr).le, hgap⟩
  refine mem_filter.mpr ⟨hi, he, ?_⟩
  rw [hempty, card_empty, Nat.cast_zero]
  have hm4 := (mem_Icc.mp hi).1
  have hm1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hm0 := zero_lt_one.trans hm1
  have hl := Real.log_pos hm1
  positivity

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid.eventually_close_primes_terminal
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid.exists_density_count_below_seven_eighths
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid.exists_close_primes_below_seven_eighths
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid.eventually_close_primes_seven_eighths
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid.exists_almost_equal_goldbach_below_seven_eighths
