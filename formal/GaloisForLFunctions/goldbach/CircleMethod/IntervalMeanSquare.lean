import GaloisForLFunctions.goldbach.CircleMethod.IntervalFourier
import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingCharacterPrimes

/-!
# A mean square estimate for Goldbach intervals

Keep the dyadic prime factor intact on the minor arcs. For each reduced
rational, compare the prime product on its own arc with the model on the
whole grid. The complete model decays off its arc. Inside the arc, multiply
a uniform approximation by a trivial bound proportional to interval length.
This preserves that length in the final mean square estimate.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.Intervals

open Finset Filter
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.Goldbach.MajorArcs
open scoped Classical

noncomputable section
set_option autoImplicit false

private theorem norm_amplitude_le {q : ℕ} (hq : 0 < q) : ‖amplitude q‖ ≤ 1 := by
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  rw [amplitude, norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith only [hφ]), one_mul]
  rw [Complex.norm_intCast]
  exact hμ.trans hφ

private theorem norm_model_le {c : ℕ × ℕ} (hc : 0 < c.1) (n : ℕ) :
    ‖model c n‖ ≤ 1 := by
  rw [model, norm_mul, norm_ex, mul_one]
  exact norm_amplitude_le hc

private theorem norm_prime_le {N n : ℕ} (hn : 0 < n) (hu : n ≤ 2 * N) :
    ‖prime n‖ ≤ Real.log ((2 * N : ℕ) : ℝ) := by
  by_cases hp : n.Prime
  · rw [prime, if_pos hp, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
    exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hu)
  · rw [prime, if_neg hp, norm_zero]
    exact Real.log_natCast_nonneg _

private theorem grid_model (R A B r : ℕ) (c : ℕ × ℕ) :
    grid (model c) R A B r =
      amplitude c.1 * ∑ n ∈ Ioc A B, ex ((n : ℝ) * circOffset R c.1 c.2 r) := by
  rw [grid, mul_sum]
  obtain ⟨m, h⟩ := eq_int_add_fractSym ((r : ℝ) / R - (c.2 : ℝ) / c.1)
  refine sum_congr rfl fun n _ => ?_
  rw [model, mul_assoc, ← ex_add,
    show -((c.2 : ℝ) * n / c.1) + n * r / R =
      n * ((r : ℝ) / R - (c.2 : ℝ) / c.1) by ring]
  exact congrArg (amplitude c.1 * ·) (ex_natCast_mul_of_eq_add_int n m (by
    unfold circOffset
    linarith only [h]))

private theorem grid_prime_offset (R A B r : ℕ) (c : ℕ × ℕ) :
    grid prime R A B r = ∑ p ∈ (Ioc A B).filter Nat.Prime,
      (Real.log p : ℂ) * ex ((p : ℝ) * ((c.2 : ℝ) / c.1 + circOffset R c.1 c.2 r)) := by
  have h : grid prime R A B r = ∑ p ∈ (Ioc A B).filter Nat.Prime,
      (Real.log p : ℂ) * ex ((p : ℝ) * r / R) := by
    simp only [grid, prime, sum_filter, ite_mul, zero_mul]
  rw [h]
  obtain ⟨m, hm⟩ := eq_int_add_fractSym ((r : ℝ) / R - (c.2 : ℝ) / c.1)
  refine sum_congr rfl fun p _ => ?_
  rw [mul_div_assoc]
  exact congrArg ((Real.log p : ℂ) * ·) (ex_natCast_mul_of_eq_add_int p m (by
    unfold circOffset
    linarith only [hm]))

/-- Every positive power eventually dominates any fixed constant. -/
theorem eventually_pow_ge (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-- Domination of any fixed power of the logarithm on the natural scale. -/
theorem eventually_log_pow_le (k : ℕ) {s C : ℝ} (hs : 0 < s) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, Real.log N ^ k ≤ C * (N : ℝ) ^ s := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound hc
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho] with N h
  simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) s)] using h

theorem log_two_mul_le {N : ℕ} (hn : 3 ≤ N) :
    Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_two_lt_d9, one_le_log_of_three_le hn]

private theorem center_bounds {N : ℕ} {c : ℕ × ℕ} (hc : c ∈ fareyCenters (cutoff N)) :
    0 < c.1 ∧ (c.1 : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) ∧ c.2.Coprime c.1 := by
  have ht := mem_Icc.mp (mem_product.mp (mem_filter.mp hc).1).1
  exact ⟨ht.1, (Nat.cast_le.mpr ht.2).trans (Nat.floor_le (by positivity)), (mem_filter.mp hc).2.2⟩

private theorem eventually_disjoint :
    ∀ᶠ N : ℕ in atTop, (↑(fareyCenters (cutoff N)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun c => innerMajorArc N c.1 c.2) := by
  filter_upwards [eventually_ge_atTop 1, eventually_pow_ge 3 (show (0 : ℝ) < 599 / 600 by norm_num)]
    with N hn hpow
  have hx : (0 : ℝ) < N := by exact_mod_cast hn
  have hq : (cutoff N : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) := Nat.floor_le (by positivity)
  have hd : 2 * (cutoff N : ℝ) ^ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) < N := by
    calc
      _ ≤ 2 * ((N : ℝ) ^ (1 / 3000 : ℝ)) ^ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) := by gcongr
      _ = 2 * (N : ℝ) ^ (1 / 600 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        norm_num
      _ < (N : ℝ) ^ (599 / 600 : ℝ) * (N : ℝ) ^ (1 / 600 : ℝ) :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num) hpow) (by positivity)
      _ = N := by rw [← Real.rpow_add hx]; norm_num
  exact fun _ hc _ hd' hne => disjoint_innerMajorArc hn hd hc hd' hne

private theorem eventually_prefix :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ fareyCenters (cutoff N), ∀ r ∈ innerMajorArc N c.1 c.2,
      ∀ B, N ≤ B → B ≤ 2 * N →
        ‖grid prime (5 * N) N B r - grid (model c) (5 * N) N B r‖ ≤
          (N : ℝ) ^ (984 / 1000 : ℝ) := by
  obtain ⟨N₀, hmaj⟩ := exists_norm_sum_primeLog_majorArc_sub_le
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 3,
    eventually_pow_ge 16 (show (0 : ℝ) < 1 / 1000 by norm_num),
    eventually_log_pow_le 1 (show (0 : ℝ) < 1 / 1000 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with N hn hn3 hw hl
  rw [pow_one] at hl
  have hx : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hx0 : (0 : ℝ) < N := zero_lt_one.trans hx
  intro c hc r hr B hb hb'
  obtain ⟨hq, hq', hcop⟩ := center_bounds hc
  have hqn : (c.1 : ℝ) < N := hq'.trans_lt (by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hx
      (show (1 / 3000 : ℝ) < 1 by norm_num))
  have hlog : 8 + Real.log (c.1 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := by
    linarith only [Real.log_le_log (Nat.cast_pos.mpr hq) hqn.le, hw, hl]
  have hθ : |circOffset (5 * N) c.1 c.2 r| * N ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
    (le_div_iff₀ hx0).mp (mem_filter.mp hr).2
  have hvar : 1 + 2 * Real.pi * |circOffset (5 * N) c.1 c.2 r| * N ≤
      (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc (2 * Real.pi)]
    have hm := mul_le_mul (show 2 * Real.pi ≤ 8 by linarith only [Real.pi_lt_four])
      hθ (by positivity) (by norm_num)
    nlinarith only [hw, hm, mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hx0.le (1 / 1000 : ℝ))]
  rw [grid_prime_offset _ _ _ _ c, grid_model]
  refine (hmaj N hn c.2 c.1 hcop hq (by exact_mod_cast hqn) _ B hb hb').trans ?_
  have hp : 0 ≤ Real.log (c.1 : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ (N : ℝ) ^ (1 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
        (N : ℝ) ^ (49 / 50 : ℝ) * ((N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hq' hlog (by positivity)
        (by positivity)) (by positivity)) hvar (by positivity) (by positivity)
    _ ≤ _ := by
      simp only [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)

private theorem eventually_block :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ fareyCenters (cutoff N), ∀ r ∈ innerMajorArc N c.1 c.2,
      ∀ A B, N ≤ A → A ≤ B → B ≤ 2 * N →
        ‖grid prime (5 * N) A B r - grid (model c) (5 * N) A B r‖ ≤
          2 * (N : ℝ) ^ (984 / 1000 : ℝ) := by
  filter_upwards [eventually_prefix] with N h
  intro c hc r hr A B ha hab hb
  have ht : grid prime (5 * N) A B r - grid (model c) (5 * N) A B r =
      (grid prime (5 * N) N B r - grid (model c) (5 * N) N B r) -
      (grid prime (5 * N) N A r - grid (model c) (5 * N) N A r) := by
    rw [← grid_add prime _ _ ha hab, ← grid_add (model c) _ _ ha hab]
    ring
  rw [ht, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h c hc r hr B (ha.trans hab) hb)
    (h c hc r hr A ha (hab.trans hb)))

/-- A uniform error estimate and a length-sensitive trivial estimate can be
multiplied instead of squaring either one. -/
private theorem product_interpolation {s t u v : ℂ} {D H E : ℝ}
    (hs : ‖s‖ ≤ D) (ht : ‖t‖ ≤ D) (hu : ‖u‖ ≤ D)
    (ht' : ‖t‖ ≤ H) (hv : ‖v‖ ≤ H) (hsu : ‖s - u‖ ≤ E) (htv : ‖t - v‖ ≤ E) :
    ‖s * t - u * v‖ ^ 2 ≤ (2 * E * D) * (2 * D * H) := by
  have d := (norm_nonneg _).trans hs
  have e := (norm_nonneg _).trans hsu
  have ha : ‖s * t - u * v‖ ≤ 2 * E * D := by
    rw [show s * t - u * v = (s - u) * t + u * (t - v) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ E * D + D * E := by gcongr
      _ = _ := by ring
  have hb : ‖s * t - u * v‖ ≤ 2 * D * H := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ D * H + D * H := by gcongr
      _ = _ := by ring
  rw [sq]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

private theorem eventually_near :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ fareyCenters (cutoff N), ∀ r ∈ innerMajorArc N c.1 c.2,
      ∀ A B, N ≤ A → A ≤ B → B ≤ 2 * N →
        ‖pairGrid prime N A B r - pairGrid (model c) N A B r‖ ^ 2 ≤
          8 * (N : ℝ) ^ (2987 / 1000 : ℝ) * (↑(B - A) : ℝ) := by
  filter_upwards [eventually_block, eventually_ge_atTop 3,
    eventually_log_pow_le 1 (show (0 : ℝ) < 1 / 1000 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with N h hn hl
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 := zero_lt_one.trans_le hx
  rw [pow_one] at hl
  let W := (N : ℝ) ^ (1 / 1000 : ℝ)
  have hw : 1 ≤ W := Real.one_le_rpow hx (by norm_num)
  have hlog : Real.log ((2 * N : ℕ) : ℝ) ≤ W := by
    unfold W
    linarith only [log_two_mul_le hn, hl]
  intro c hc r hr A B ha hab hb
  have hp {a b : ℕ} (hb' : b ≤ 2 * N) :
      ‖grid prime (5 * N) a b r‖ ≤ (↑(b - a) : ℝ) * W := by
    refine norm_grid_le fun n hn' => ?_
    obtain ⟨hl', hu⟩ := mem_Ioc.mp hn'
    exact (norm_prime_le (by omega : 0 < n) (hu.trans hb')).trans hlog
  have hv (a b : ℕ) : ‖grid (model c) (5 * N) a b r‖ ≤ (↑(b - a) : ℝ) * W :=
    norm_grid_le fun n _ => (norm_model_le (center_bounds hc).1 n).trans hw
  have hs := hp (a := N) (b := 2 * N) le_rfl
  have hu := hv N (2 * N)
  rw [show 2 * N - N = N by omega] at hs hu
  have ht := hp (a := A) hb
  have ht' := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (show B - A ≤ N by omega)) (by positivity : 0 ≤ W))
  refine (product_interpolation hs ht' hu ht (hv A B)
    (h c hc r hr N (2 * N) le_rfl (by omega) le_rfl) (h c hc r hr A B ha hab hb)).trans ?_
  have hid : (N : ℝ) ^ (2987 / 1000 : ℝ) =
      (N : ℝ) ^ (984 / 1000 : ℝ) * ((N : ℝ) * W) * ((N : ℝ) * W) * W := by
    have he : (2987 / 1000 : ℝ) = 984 / 1000 + (1 + 1 / 1000) + (1 + 1 / 1000) + 1 / 1000 :=
      by norm_num
    rw [he]
    simp only [Real.rpow_add hx0, Real.rpow_one, W]
  rw [hid]
  exact le_of_eq (by ring)

/-- Prime product restricted to one arc, minus that center's complete model. -/
private def localError (N A B : ℕ) (c : ℕ × ℕ) (r : ℕ) : ℂ :=
  (if r ∈ innerMajorArc N c.1 c.2 then pairGrid prime N A B r else 0) -
    pairGrid (model c) N A B r

private theorem far_grid_le {N r : ℕ} {c : ℕ × ℕ} (hn : 0 < N) (hc : 0 < c.1)
    (hr : r ∈ range (5 * N)) (ho : r ∉ innerMajorArc N c.1 c.2) :
    ‖grid (model c) (5 * N) N (2 * N) r‖ ≤ (N : ℝ) ^ (999 / 1000 : ℝ) := by
  have hx : (0 : ℝ) < N := by exact_mod_cast hn
  let θ := circOffset (5 * N) c.1 c.2 r
  have hθ : (N : ℝ) ^ (1 / 1000 : ℝ) / N < |θ| :=
    lt_of_not_ge fun h => ho (mem_filter.mpr ⟨hr, h⟩)
  have hpos : 0 < |θ| := lt_trans (by positivity) hθ
  rw [grid_model, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_amplitude_le hc)).trans ?_
  refine (norm_dyadicIntervalGridSum_le_inv_two_abs N (abs_pos.mp hpos)
    (show |θ| ≤ 1 / 2 from abs_fractSym_le _)).trans ?_
  calc
    _ ≤ 1 / ((N : ℝ) ^ (1 / 1000 : ℝ) / N) := by
      gcongr
      linarith only [hθ, hpos]
    _ = _ := by
      rw [one_div, inv_div, show (999 / 1000 : ℝ) = 1 - 1 / 1000 by norm_num,
        Real.rpow_sub hx, Real.rpow_one]

private theorem eventually_local_square :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ fareyCenters (cutoff N),
      ∀ A B, N ≤ A → A ≤ B → B ≤ 2 * N →
        ∑ r ∈ range (5 * N), ‖localError N A B c r‖ ^ 2 ≤
          89 * ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (1998 / 1000 : ℝ) * (↑(B - A) : ℝ) := by
  filter_upwards [eventually_near, eventually_ge_atTop 1] with N h hn
  intro c hc A B ha hab hb
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hx0 := zero_lt_one.trans_le hx
  have hq := (center_bounds hc).1
  let S := innerMajorArc N c.1 c.2
  let f := fun r => ‖localError N A B c r‖ ^ 2
  let U := ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (1998 / 1000 : ℝ) * (↑(B - A) : ℝ)
  have hnear : ∑ r ∈ (range (5 * N)).filter (· ∈ S), f r ≤ 88 * U := by
    have hcard : (S.card : ℝ) ≤ 11 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      refine (card_innerMajorArc_le rfl hn (by positivity : 0 ≤ (N : ℝ) ^ (1 / 1000 : ℝ))
        c.1 c.2).trans ?_
      linarith only [Real.one_le_rpow hx (show (0 : ℝ) ≤ 1 / 1000 by norm_num)]
    have hs : (range (5 * N)).filter (· ∈ S) = S := by
      ext r
      exact mem_filter.trans ⟨fun a => a.2, fun hr => ⟨(mem_filter.mp hr).1, hr⟩⟩
    rw [hs]
    calc
      _ ≤ ∑ _r ∈ S, 8 * (N : ℝ) ^ (2987 / 1000 : ℝ) * (↑(B - A) : ℝ) := by
        refine sum_le_sum fun r hr => ?_
        unfold f localError
        rw [if_pos hr]
        exact h c hc r hr A B ha hab hb
      _ ≤ 11 * (N : ℝ) ^ (1 / 1000 : ℝ) * (8 * (N : ℝ) ^ (2987 / 1000 : ℝ) *
          (↑(B - A) : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 88 * (N : ℝ) ^ (2988 / 1000 : ℝ) * (↑(B - A) : ℝ) := by
        rw [show (2988 / 1000 : ℝ) = 1 / 1000 + 2987 / 1000 by norm_num, Real.rpow_add hx0]
        ring
      _ ≤ 88 * U := by
        have hr : (N : ℝ) ≤ ((5 * N : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 5 * N by omega)
        have hp : (N : ℝ) ^ (2988 / 1000 : ℝ) ≤
            ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (1998 / 1000 : ℝ) := by
          refine (Real.rpow_le_rpow_of_exponent_le hx
            (show (2988 / 1000 : ℝ) ≤ 1 + 1998 / 1000 by norm_num)).trans ?_
          rw [Real.rpow_add hx0, Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hr (by positivity)
        unfold U
        rw [mul_assoc 88]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by norm_num)
  have hfar : ∑ r ∈ (range (5 * N)).filter (fun r => r ∉ S), f r ≤ U := by
    calc
      _ ≤ ∑ r ∈ (range (5 * N)).filter (fun r => r ∉ S),
            ((N : ℝ) ^ (999 / 1000 : ℝ)) ^ 2 * ‖grid (model c) (5 * N) A B r‖ ^ 2 := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hr, ho⟩ := mem_filter.mp hr
        unfold f localError pairGrid
        rw [if_neg ho, zero_sub, norm_neg, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (far_grid_le hn hq hr ho) 2) (sq_nonneg _)
      _ ≤ ((N : ℝ) ^ (999 / 1000 : ℝ)) ^ 2 *
            ∑ r ∈ range (5 * N), ‖grid (model c) (5 * N) A B r‖ ^ 2 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)) (sq_nonneg _)
      _ ≤ ((N : ℝ) ^ (999 / 1000 : ℝ)) ^ 2 *
            (((5 * N : ℕ) : ℝ) * ((↑(B - A) : ℝ) * 1 ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_sq_grid_le (by omega) (fun n _ => norm_model_le hq n))
          (sq_nonneg _)
      _ = U := by
        unfold U
        rw [← Real.rpow_mul_natCast hx0.le, show (999 / 1000 : ℝ) * ↑(2 : ℕ) =
          1998 / 1000 by norm_num]
        ring
  rw [← sum_filter_add_sum_filter_not _ (· ∈ S) f]
  exact (add_le_add hnear hfar).trans (le_of_eq (by unfold U; ring))

private theorem card_centers_le {N : ℕ} (hn : 1 ≤ N) :
    ((fareyCenters (cutoff N)).card : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 3000 : ℝ) := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hx0 := zero_lt_one.trans_le hx
  have hq : (cutoff N : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) := Nat.floor_le (by positivity)
  have h1 := Real.one_le_rpow hx (show (0 : ℝ) ≤ 1 / 3000 by norm_num)
  unfold fareyCenters
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  calc
    _ ≤ (N : ℝ) ^ (1 / 3000 : ℝ) * (2 * (N : ℝ) ^ (1 / 3000 : ℝ)) :=
      mul_le_mul hq (by linarith only [hq, h1]) (by positivity) (by positivity)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hx0]; norm_num

private theorem eventually_centers_square :
    ∀ᶠ N : ℕ in atTop, ∀ A B, N ≤ A → A ≤ B → B ≤ 2 * N →
      ∑ r ∈ range (5 * N), ‖∑ c ∈ fareyCenters (cutoff N), localError N A B c r‖ ^ 2 ≤
        356 * ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (2 - 1 / 3000 : ℝ) * (↑(B - A) : ℝ) := by
  filter_upwards [eventually_local_square, eventually_ge_atTop 1] with N h hn
  intro A B ha hab hb
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hn
  let C := fareyCenters (cutoff N)
  let U := 89 * ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (1998 / 1000 : ℝ) * (↑(B - A) : ℝ)
  calc
    _ ≤ ∑ r ∈ range (5 * N), (C.card : ℝ) * ∑ c ∈ C, ‖localError N A B c r‖ ^ 2 :=
      sum_le_sum fun r _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        sq_sum_le_card_mul_sum_sq
    _ ≤ (C.card : ℝ) * ∑ _c ∈ C, U := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun c hc => h c hc A B ha hab hb) (by positivity)
    _ ≤ (2 * (N : ℝ) ^ (2 / 3000 : ℝ)) ^ 2 * U := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (card_centers_le hn) 2) (by unfold U; positivity)
    _ = 356 * ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (2 - 1 / 1500 : ℝ) * (↑(B - A) : ℝ) := by
      have hpow : (N : ℝ) ^ (2 - 1 / 1500 : ℝ) =
          ((N : ℝ) ^ (2 / 3000 : ℝ)) ^ 2 * (N : ℝ) ^ (1998 / 1000 : ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), ← Real.rpow_add (zero_lt_one.trans_le hx)]
        norm_num
      rw [hpow]
      unfold U
      ring
    _ ≤ _ := by
      have hs := Real.rpow_le_rpow_of_exponent_le hx
        (show (2 - 1 / 1500 : ℝ) ≤ 2 - 1 / 3000 by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)

/-- Product on the complementary frequencies. -/
private def minor (N A B r : ℕ) : ℂ :=
  if r ∈ majorArcGrid N then 0 else pairGrid prime N A B r

private theorem eventually_minor_square :
    ∀ᶠ N : ℕ in atTop, ∀ A B, N ≤ A → A ≤ B → B ≤ 2 * N →
      ∑ r ∈ range (5 * N), ‖minor N A B r‖ ^ 2 ≤
        4 * ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (2 - 1 / 3000 : ℝ) * (↑(B - A) : ℝ) *
          Real.log ((2 * N : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, hsup⟩ :=
    exists_norm_dyadicPrimeGridSum_minor_le exists_norm_sum_primeLog_majorArc_sub_le
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hn hn1
  intro A B _ _ hb
  let K := 2 * (N : ℝ) ^ (5999 / 6000 : ℝ)
  calc
    _ ≤ ∑ r ∈ range (5 * N), K ^ 2 * ‖grid prime (5 * N) A B r‖ ^ 2 := by
      refine sum_le_sum fun r hr => ?_
      by_cases hm : r ∈ majorArcGrid N
      · rw [minor, if_pos hm, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        positivity
      rw [minor, if_neg hm, pairGrid, norm_mul, mul_pow, grid_prime]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (hsup N hn r (mem_filter.mpr ⟨hr, hm⟩)) 2) (sq_nonneg _)
    _ ≤ K ^ 2 * (((5 * N : ℕ) : ℝ) * ((↑(B - A) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ^ 2)) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_sq_grid_le (by omega) ?_) (sq_nonneg _)
      intro n h
      obtain ⟨h1, h2⟩ := mem_Ioc.mp h
      exact norm_prime_le (by omega) (h2.trans hb)
    _ = _ := by
      unfold K
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
        show (5999 / 6000 : ℝ) * ↑(2 : ℕ) = 2 - 1 / 3000 by norm_num]
      ring

private theorem eventually_split :
    ∀ᶠ N : ℕ in atTop, ∀ A B r, remainderGrid N A B r =
      minor N A B r + ∑ c ∈ fareyCenters (cutoff N), localError N A B c r := by
  filter_upwards [eventually_disjoint] with N hd
  intro A B r
  unfold remainderGrid minor localError
  rw [sum_sub_distrib]
  by_cases hr : r ∈ majorArcGrid N
  · obtain ⟨c, hc, hrc⟩ := mem_biUnion.mp hr
    change c ∈ fareyCenters (cutoff N) at hc
    have he : (∑ d ∈ fareyCenters (cutoff N),
        if r ∈ innerMajorArc N d.1 d.2 then pairGrid prime N A B r else 0) =
        pairGrid prime N A B r := by
      rw [sum_eq_single_of_mem c hc, if_pos hrc]
      intro d hdc hne
      exact if_neg fun hrd => disjoint_left.mp (hd hdc hc hne) hrd hrc
    rw [if_pos hr, zero_add, he]
  · have hnone (c : ℕ × ℕ) (hc : c ∈ fareyCenters (cutoff N)) :
        r ∉ innerMajorArc N c.1 c.2 := fun h => hr (mem_biUnion.mpr ⟨c, hc, h⟩)
    have he : (∑ d ∈ fareyCenters (cutoff N),
        if r ∈ innerMajorArc N d.1 d.2 then pairGrid prime N A B r else 0) = 0 :=
      sum_eq_zero fun c hc => if_neg (hnone c hc)
    rw [if_neg hr, he, zero_sub, sub_eq_add_neg]

/-- Mean square of the sharp interval error. The bound is proportional to
`B - A`, uniformly down to a single integer and without restricting the targets. -/
theorem eventually_discrepancy_square :
    ∀ᶠ N : ℕ in atTop, ∀ A B, N ≤ A → A ≤ B → B ≤ 2 * N →
      ∑ M ∈ range (5 * N), discrepancy N M A B ^ 2 ≤
        (720 * (N : ℝ) ^ (2 - 1 / 3000 : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ^ 2) *
          (↑(B - A) : ℝ) := by
  filter_upwards [eventually_split, eventually_centers_square, eventually_minor_square,
    eventually_ge_atTop 3] with N hs hc hm hn
  intro A B ha hab hb
  have hr : 0 < 5 * N := by omega
  let U := ((5 * N : ℕ) : ℝ) * (N : ℝ) ^ (2 - 1 / 3000 : ℝ) * (↑(B - A) : ℝ)
  let L := Real.log ((2 * N : ℕ) : ℝ)
  have hu : 0 ≤ U := by unfold U; positivity
  have hl : 1 ≤ L := one_le_log_of_three_le (by omega)
  have hmul : U ≤ U * L ^ 2 := le_mul_of_one_le_right hu (one_le_pow₀ hl)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0 : ℝ) < ↑(5 * N : ℕ))
  refine (sum_sq_coeff_le hr (remainderGrid N A B)).trans ?_
  calc
    _ ≤ ∑ r ∈ range (5 * N), 2 * (‖minor N A B r‖ ^ 2 +
          ‖∑ c ∈ fareyCenters (cutoff N), localError N A B c r‖ ^ 2) := by
      refine sum_le_sum fun r _ => ?_
      rw [hs]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
    _ ≤ 2 * (4 * U * L ^ 2 + 356 * U) := by
      rw [← mul_sum, sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
      · exact (hm A B ha hab hb).trans (le_of_eq (by unfold U L; ring))
      · exact (hc A B ha hab hb).trans (le_of_eq (by unfold U; ring))
    _ ≤ 720 * U * L ^ 2 := by linarith only [hmul]
    _ = _ := by unfold U L; ring

end

end GaloisForLFunctions.Goldbach.CircleMethod.Intervals

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.Intervals.eventually_discrepancy_square
