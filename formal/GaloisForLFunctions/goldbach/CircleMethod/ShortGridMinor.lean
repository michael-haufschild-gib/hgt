import GaloisForLFunctions.goldbach.CircleMethod.ShortGridMajor
import GaloisForLFunctions.goldbach.CircleMethod.ShortGridVinogradov

/-!
# Minor arcs on the short Goldbach grid

Dirichlet approximation leaves only denominators above the major cutoff.
Just above it use the individual consequence of the numerator square sum,
then switch to Vinogradov. The two estimates meet near `X^0.1250805`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Filter Finset
open GaloisForLFunctions.LogarithmicChowla GaloisForLFunctions.PrimeExponentialSums
open Intervals
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- Minor-arc scale including the constant losses from partial summation. -/
def minorBound (X : ℕ) : ℝ := (X : ℝ) ^ (9374599 / 10000000 : ℝ)

private theorem approximate {H K r : ℕ} {V : ℝ} (hv : 0 < V) (hv' : V ≤ H)
    (hr : r ∈ range (5 * H)) (hmin : r ∉ major H K V) :
    ∃ q a : ℕ, K < q ∧ (q : ℝ) ≤ H / V ∧ a ∈ nums q ∧
      |circOffset (5 * H) q a r| * H ≤ V / q := by
  have hh := hv.trans_le hv'
  have h1 := (one_le_div hv).mpr hv'
  have hp : 0 < ⌊(H : ℝ) / V⌋₊ := Nat.le_floor (by simpa using h1)
  let x := (r : ℝ) / (5 * H : ℕ)
  obtain ⟨m, b, q, hq, hq', hc, he⟩ := exists_coprime_approx x hp
  have hq0 := (Nat.cast_pos (α := ℝ)).mpr hq
  have hu : (q : ℝ) ≤ H / V := (Nat.cast_le.mpr hq').trans (Nat.floor_le (by positivity))
  have ha : b % q ∈ nums q := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt b hq), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec q b, Nat.gcd_comm]
    exact hc
  have hb : (b : ℝ) / q = ((b / q : ℕ) : ℝ) + ((b % q : ℕ) : ℝ) / q := by
    have h : (b : ℝ) = (q : ℝ) * ((b / q : ℕ) : ℝ) + ((b % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod b q).symm
    rw [h, add_div, mul_div_cancel_left₀ _ hq0.ne']
  have hθ : |circOffset (5 * H) q (b % q) r| ≤ V / q / H := by
    refine (abs_fractSym_le_of_sub_int (x - ((b % q : ℕ) : ℝ) / q)
      (m + ((b / q : ℕ) : ℤ))).trans ?_
    rw [show x - ((b % q : ℕ) : ℝ) / q - ((m + ((b / q : ℕ) : ℤ) : ℤ) : ℝ) =
      x - m - (b : ℝ) / q by push_cast; linarith only [hb]]
    refine he.trans ((one_div_le_one_div_of_le (by positivity : 0 < (q : ℝ) * (H / V))
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le hq0.le)).trans_eq ?_)
    field_simp
  refine ⟨q, b % q, ?_, hu, ha, (le_div_iff₀ hh).mp hθ⟩
  by_contra! h
  have hqk : (q, b % q) ∈ fareyCenters K := by
    have hm := Nat.mod_lt b hq
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hq, h⟩,
      mem_range.mpr (show b % q < K + 1 by omega)⟩,
      hm, (mem_filter.mp ha).2⟩
  exact hmin (mem_biUnion.mpr ⟨(q, b % q), hqk, mem_filter.mpr ⟨hr, hθ⟩⟩)

private theorem partial_bound {H : ℕ} (w : ℕ → ℂ) (θ : ℝ) {B : ℝ}
    (hp : ∀ t, H ≤ t → t ≤ 2 * H → ‖∑ n ∈ Ioc H t, w n‖ ≤ B) :
    ‖∑ n ∈ Ioc H (2 * H), w n * ex ((n : ℝ) * θ)‖ ≤ B * (1 + 8 * (|θ| * H)) := by
  have hb := (norm_nonneg _).trans (hp _ le_rfl (by omega))
  refine (norm_sum_mul_le_of_partial w (fun n => ex ((n : ℝ) * θ)) (by omega) hp).trans
    (mul_le_mul_of_nonneg_left ?_ hb)
  rw [norm_ex]
  have hstep (n : ℕ) : ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤ 8 * |θ| := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ex_add,
      show ∀ z t : ℂ, z * t - z = z * (t - 1) from fun z t => by ring,
      norm_mul, norm_ex, one_mul]
    exact phase_step θ
  refine add_le_add le_rfl ((sum_le_sum (fun n _ => hstep n)).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * H - H = H by omega]
  ring

private theorem eventually_medium_prefix :
    ∀ᶠ X : ℕ in atTop, ∀ {q a t : ℕ}, 0 < q → a ∈ nums q → (q : ℝ) ≤ transition X →
      width X ≤ t → t ≤ 2 * width X →
      ‖∑ n ∈ Ioc (width X) t, residual (shift X) q a n‖ ≤ Real.sqrt q * err X := by
  filter_upwards [eventually_numerators, eventually_window, eventually_scale
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (1250805 / 10000000 : ℝ) < 1)]
    with X hn hw hs
  intro q a t hq ha hqt ht ht'
  rw [Real.rpow_one] at hs
  change 3 * transition X ≤ (X : ℝ) at hs
  have hq' : 3 * q ≤ X := by
    exact_mod_cast (show 3 * (q : ℝ) ≤ X by linarith only [hqt, hs])
  have hqa : q ≤ shift X + width X := by omega
  have hb := hn hq hqa hw.2.1 ht (by omega)
  have he := err_nonneg X
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (single_le_sum (f := fun b =>
    ‖∑ n ∈ Ioc (width X) t, residual (shift X) q b n‖ ^ 2)
    (fun _ _ => sq_nonneg _) ha).trans hb

/-- Even the weakest squarefree totient estimate controls the residual
geometric main term beyond the major arcs. -/
private theorem small_model {X q : ℕ} (hx : 1 ≤ X) (hq : level X < q) (a r : ℕ) :
    ‖approx (shift X) (width X) (q, a) r‖ ≤ 2 * largeError X := by
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx'
  have hq0 : 0 < q := by omega
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  simp only [approx, norm_mul, norm_ex, one_mul]
  by_cases hs : Squarefree q
  · have hq' := (Nat.floor_lt (by positivity : 0 ≤ (X : ℝ) ^ (1250402 / 10000000 : ℝ))).mp hq
    have ht : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
      exact_mod_cast le_two_mul_totient_sq_of_squarefree hs
    have he : (X : ℝ) ^ (625201 / 10000000 : ℝ) ≤ 2 * q.totient := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [← Real.rpow_mul_natCast hx0.le, mul_pow]
      rw [show (625201 / 10000000 : ℝ) * ↑(2 : ℕ) = 1250402 / 10000000 by norm_num]
      linarith only [ht, hq', sq_nonneg (q.totient : ℝ)]
    have hs' : gap X ≤ 2 * largeError X * q.totient := by
      have hz := mul_le_mul_of_nonneg_left he
        (show 0 ≤ largeError X by unfold largeError; positivity)
      refine le_trans ?_ (hz.trans_eq (by ring))
      rw [gap, largeError, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
    refine (mul_le_mul (amplitude_le q)
      ((norm_dyadicIntervalGridSum_le _ _).trans (width_le X)) (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hφ]
    exact hs'
  · simp only [amplitude, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,
      Int.cast_zero, zero_div, norm_zero, zero_mul]
    unfold largeError
    positivity

private theorem medium_algebra {X q : ℕ} (hx : 1 ≤ X)
    (hq : (X : ℝ) ^ (1250401 / 10000000 : ℝ) ≤ q) (hu : (q : ℝ) ≤ transition X)
    {W : ℝ} (hw : 0 ≤ W) (hw' : W ≤ radius X / q) :
    Real.sqrt q * err X * (1 + 8 * W) ≤ 9 * largeError X := by
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx'
  have he := err_nonneg X
  have hY : radius X / q ≤ (X : ℝ) ^ (4 / 10000000 : ℝ) := by
    refine (div_le_div_of_nonneg_left (radius_pos hx).le (by positivity) hq).trans_eq ?_
    rw [radius, ← Real.rpow_sub hx0]
    norm_num
  have h1 := Real.one_le_rpow hx' (show (0 : ℝ) ≤ 4 / 10000000 by norm_num)
  calc
    _ ≤ Real.sqrt (transition X) * err X * (9 * (X : ℝ) ^ (4 / 10000000 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu) he)
        (by linarith only [hY, h1, hw']) (by positivity) (by positivity)
    _ = 9 * (X : ℝ) ^ (93745965 / 100000000 : ℝ) := by
      rw [Real.sqrt_eq_rpow, transition, err, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
        mul_left_comm, ← Real.rpow_add hx0]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)) (by norm_num)

private theorem eventually_medium :
    ∀ᶠ X : ℕ in atTop, ∀ {q a r : ℕ}, level X < q → a ∈ nums q → (q : ℝ) ≤ transition X →
      |circOffset (5 * width X) q a r| * width X ≤ radius X / q →
      ‖signal (shift X) (width X) r‖ ≤ 11 * largeError X := by
  filter_upwards [eventually_ge_atTop 1, eventually_level, eventually_medium_prefix]
    with X hx hk hp
  intro q a r hq ha hu hθ
  have hq' := hk.1.trans (Nat.cast_le.mpr hq.le)
  have he := partial_bound (residual (shift X) q a) (circOffset (5 * width X) q a r)
    (hp (by omega) ha hu)
  rw [← norm_error] at he
  have he' := he.trans (medium_algebra hx hq' hu (by positivity) hθ)
  have hm := small_model hx hq a r
  have ht := norm_add_le (signal (shift X) (width X) r - approx (shift X) (width X) (q, a) r)
    (approx (shift X) (width X) (q, a) r)
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add he' hm).trans_eq (by ring))

private theorem eventually_large :
    ∀ᶠ X : ℕ in atTop, ∀ {q a r : ℕ}, 0 < q → a.Coprime q → transition X ≤ q →
      (q : ℝ) ≤ width X / radius X →
      |circOffset (5 * width X) q a r| * width X ≤ radius X / q →
      ‖signal (shift X) (width X) r‖ ≤ 27 * largeError X := by
  filter_upwards [eventually_ge_atTop 1, eventually_window, eventually_large_prefix]
    with X hx hw hp
  intro q a r hq ha hq' hu hθ
  have hU := (div_le_one (Nat.cast_pos.mpr hq)).mpr ((radius_le_transition hx).trans hq')
  have ht (t : ℕ) (ht : width X ≤ t) (ht' : t ≤ 2 * width X) :
      ‖∑ n ∈ Ioc (width X) t, rational q a (shift X + n)‖ ≤ 3 * largeError X := by
    rw [shift_Ioc (shift X) _ _ (rational q a)]
    exact hp hq ha hq' hu hw.1 (by omega) (by omega)
  have he := partial_bound (fun n => rational q a (shift X + n))
    (circOffset (5 * width X) q a r) ht
  rw [← rotate_signal, norm_mul, norm_ex, one_mul] at he
  have hl : 0 ≤ largeError X := by unfold largeError; positivity
  refine he.trans ?_
  have h := mul_le_mul_of_nonneg_left (hθ.trans hU) hl
  linarith only [h]

/-- Uniform minor-arc estimate on the grid appropriate to the prime gap. -/
theorem eventually_minor :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ range (5 * width X), r ∉ major (width X) (level X) (radius X) →
      ‖signal (shift X) (width X) r‖ ≤ minorBound X := by
  filter_upwards [eventually_ge_atTop 1, eventually_separation, eventually_medium,
    eventually_large, eventually_scale (by norm_num : (0 : ℝ) < 27)
      (by norm_num : (9374598 / 10000000 : ℝ) < 9374599 / 10000000)]
    with X hx hs hm hl hb
  intro r hr hmin
  obtain ⟨q, a, hq, hu, ha, hθ⟩ := approximate (radius_pos hx) hs.2 hr hmin
  refine le_trans ?_ hb
  rcases le_total (q : ℝ) (transition X) with h | h
  · exact (hm hq ha h hθ).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · exact hl (by omega) (mem_filter.mp ha).2 h hu hθ

/-- Squared prime sum restricted to the minor arcs. -/
def minorSquare (X r : ℕ) : ℂ :=
  if r ∈ major (width X) (level X) (radius X) then 0 else signal (shift X) (width X) r ^ 2

/-- Only a negative minor coefficient can spoil the major lower bound. -/
def badTargets (X : ℕ) : Finset ℕ :=
  (range (5 * width X)).filter fun m =>
    (coeff (5 * width X) m (minorSquare X)).re < -(width X : ℝ) / 1000

private theorem eventually_minor_energy :
    ∀ᶠ X : ℕ in atTop,
      ∑ m ∈ range (5 * width X), (coeff (5 * width X) m (minorSquare X)).re ^ 2 ≤
        minorBound X ^ 2 * width X * Real.log X ^ 2 := by
  filter_upwards [eventually_width, eventually_window, eventually_minor] with X hh hw h
  have hh' : 0 < width X := by omega
  have hr : 0 < 5 * width X := by omega
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α := ℝ)).mpr hr)
  refine (sum_sq_coeff_le hr (minorSquare X)).trans ?_
  have hs (r : ℕ) (hr : r ∈ range (5 * width X)) :
      ‖minorSquare X r‖ ^ 2 ≤ minorBound X ^ 2 * ‖signal (shift X) (width X) r‖ ^ 2 := by
    unfold minorSquare
    split_ifs with hc
    · rw [norm_zero, sq, zero_mul]
      positivity
    · rw [norm_pow, sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (h r hr hc) 2) (sq_nonneg _)
  refine (sum_le_sum hs).trans ?_
  rw [← mul_sum, Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (signal_energy hh' hw.2.2.le)
    (sq_nonneg (minorBound X))).trans_eq (by ring)

private theorem eventually_local_margin :
    ∀ᶠ X : ℕ in atTop, 1000000 * minorBound X ^ 2 * Real.log X ^ 2 ≤
      (X : ℝ) ^ (8749599 / 10000000 : ℝ) * width X := by
  filter_upwards [eventually_width, eventually_ge_atTop 1,
    eventually_absorb (by norm_num : (0 : ℝ) < 2000000)
      (by norm_num : (9374599 / 10000000 : ℝ) * ↑(2 : ℕ) <
        8749599 / 10000000 + (1 - 1 / 25000)) 2] with X hw hx h
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg X), Real.rpow_add (Nat.cast_pos.mpr hx)] at h
  change 2000000 * minorBound X ^ 2 * _ ≤ _ * gap X at h
  have hh := mul_le_mul_of_nonneg_left hw.1
    (by positivity : 0 ≤ (X : ℝ) ^ (8749599 / 10000000 : ℝ))
  linarith only [hh, h, mul_nonneg (sq_nonneg (minorBound X)) (sq_nonneg (Real.log X))]

/-- Count of shifted targets on a single terminal interval. -/
theorem eventually_bad_targets :
    ∀ᶠ X : ℕ in atTop, ((badTargets X).card : ℝ) ≤ (X : ℝ) ^ (8749599 / 10000000 : ℝ) := by
  filter_upwards [eventually_width, eventually_minor_energy, eventually_local_margin]
    with X hw he hm
  have hh : (0 : ℝ) < width X := Nat.cast_pos.mpr (by omega)
  have hb : ((badTargets X).card : ℝ) * ((width X : ℝ) / 1000) ^ 2 ≤
      minorBound X ^ 2 * width X * Real.log X ^ 2 := by
    refine le_trans ?_ he
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show badTargets X ⊆ range (5 * width X) from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun m h => ?_
    have hn : (coeff (5 * width X) m (minorSquare X)).re < -(width X : ℝ) / 1000 :=
      (mem_filter.mp h).2
    rw [← sq_abs (coeff (5 * width X) m (minorSquare X)).re]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [hn, neg_le_abs (coeff (5 * width X) m (minorSquare X)).re]) _
  apply le_of_mul_le_mul_right _ (pow_pos hh 2)
  linarith only [hb, mul_le_mul_of_nonneg_right hm hh.le]

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
