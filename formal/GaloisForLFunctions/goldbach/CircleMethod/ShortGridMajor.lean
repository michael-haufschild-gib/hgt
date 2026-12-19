import GaloisForLFunctions.goldbach.CircleMethod.ShortGridAbel
import GaloisForLFunctions.goldbach.CircleMethod.ShortGridDensity

/-!
# Recovering the main term on the short grid

Replace the prime square by the rational model in mean square, then
complete each model to the entire grid. The phase of the translation
restores the original target in the Ramanujan sum.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Finset Filter
open GaloisForLFunctions.LogarithmicChowla GaloisForLFunctions.PrimeExponentialSums
open Intervals LiLiu
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- Contribution of a set of frequencies to an inverse square coefficient. -/
def project (H m : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) : ℂ :=
  (1 / ((5 * H : ℕ) : ℂ)) * ∑ r ∈ S, f r ^ 2 * ex (-((m : ℝ) * r / (5 * H : ℕ)))

theorem signal_energy {X d H : ℕ} (hh : 0 < H) (hb : d + 2 * H ≤ X) :
    ∑ r ∈ range (5 * H), ‖signal d H r‖ ^ 2 ≤
      5 * (H : ℝ) ^ 2 * Real.log X ^ 2 := by
  have hw (n : ℕ) (hn : n ∈ Ioc H (2 * H)) : ‖prime (d + n)‖ ≤ Real.log X := by
    obtain ⟨hn, hn'⟩ := mem_Ioc.mp hn
    by_cases hp : (d + n).Prime
    · rw [prime, if_pos hp, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (by omega))
    · rw [prime, if_neg hp, norm_zero]
      exact Real.log_natCast_nonneg _
  refine (sum_sq_grid_le (w := fun n => prime (d + n))
    (show 2 * H < 5 * H by omega) hw).trans_eq ?_
  rw [show 2 * H - H = H by omega, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Young's inequality with logarithmic weights pays for the mixed product. -/
private theorem square_difference (s t : ℂ) {L : ℝ} (hl : 1 ≤ L) :
    ‖s ^ 2 - t ^ 2‖ ≤ ‖s‖ ^ 2 / (10000 * L ^ 2) + 10001 * L ^ 2 * ‖s - t‖ ^ 2 := by
  have hL := zero_lt_one.trans_le hl
  have h1 : 1 ≤ L ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hl 2
  have hb : ‖s + t‖ ≤ 2 * ‖s‖ + ‖s - t‖ := by
    rw [show s + t = s + s - (s - t) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [norm_add_le s s])
  have hm : 2 * ‖s‖ * ‖s - t‖ ≤ ‖s‖ ^ 2 / (10000 * L ^ 2) +
      10000 * L ^ 2 * ‖s - t‖ ^ 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (‖s‖ - 10000 * L ^ 2 * ‖s - t‖)]
  rw [show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, norm_mul]
  have he := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖s - t‖)
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (by linarith only [hm, he])

private theorem project_difference (H m : ℕ) (S : Finset ℕ) (f g : ℕ → ℂ) :
    ‖project H m S f - project H m S g‖ ≤
      1 / (5 * (H : ℝ)) * ∑ r ∈ S, ‖f r ^ 2 - g r ^ 2‖ := by
  rw [project, project, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  exact sum_congr rfl fun _ _ => by rw [← sub_mul, norm_mul, norm_ex, mul_one]

private theorem major_prime_energy {X d H K : ℕ} {V : ℝ} (hh : 0 < H)
    (hb : d + 2 * H ≤ X) (hv : 0 ≤ V) (hd : 2 * (K : ℝ) ^ 2 * V < H) :
    ∑ c ∈ fareyCenters K, ∑ r ∈ arc H V c, ‖signal d H r‖ ^ 2 ≤
      5 * (H : ℝ) ^ 2 * Real.log X ^ 2 := by
  rw [← sum_biUnion (disjoint_arcs hh hv hd)]
  exact (sum_le_sum_of_subset_of_nonneg (major_subset H K V)
    (fun _ _ _ => sq_nonneg _)).trans (signal_energy hh hb)

private theorem energy_to_mass {H L P E : ℝ} (hh : 0 < H) (hl : 1 ≤ L)
    (hp : P ≤ 5 * H ^ 2 * L ^ 2) (he : E * L ^ 2 ≤ H ^ 2 / 100000000) :
    1 / (5 * H) * (P / (10000 * L ^ 2) + 10001 * L ^ 2 * E) ≤ H / 1000 := by
  have hL := zero_lt_one.trans_le hl
  have hp' : P / (10000 * L ^ 2) ≤ H ^ 2 / 2000 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hp]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hp', he, sq_nonneg H]

private theorem replace_square {X d H K : ℕ} {V : ℝ} (hh : 0 < H)
    (hb : d + 2 * H ≤ X) (hv : 0 ≤ V) (hd : 2 * (K : ℝ) ^ 2 * V < H)
    (hl : 1 ≤ Real.log X)
    (he : (∑ c ∈ fareyCenters K, ∑ r ∈ arc H V c, ‖signal d H r - approx d H c r‖ ^ 2) *
      Real.log X ^ 2 ≤ (H : ℝ) ^ 2 / 100000000) (m : ℕ) :
    ‖project H m (major H K V) (signal d H) -
      ∑ c ∈ fareyCenters K, project H m (arc H V c) (approx d H c)‖ ≤ (H : ℝ) / 1000 := by
  have hs : project H m (major H K V) (signal d H) =
      ∑ c ∈ fareyCenters K, project H m (arc H V c) (signal d H) := by
    rw [project, major, sum_biUnion (disjoint_arcs hh hv hd), mul_sum]
    rfl
  rw [hs, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun c _ => project_difference H m (arc H V c) (signal d H)
    (approx d H c)).trans ?_
  rw [← mul_sum]
  refine le_trans ?_ (energy_to_mass (Nat.cast_pos.mpr hh) hl (major_prime_energy hh hb hv hd) he)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [sum_div, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun c _ => sum_le_sum fun r _ => square_difference _ _ hl

private theorem eventually_replace_square :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ,
      ‖project (width X) m (major (width X) (level X) (radius X)) (signal (shift X) (width X)) -
        ∑ c ∈ fareyCenters (level X), project (width X) m (arc (width X) (radius X) c)
          (approx (shift X) (width X) c)‖ ≤ (width X : ℝ) / 1000 := by
  filter_upwards [eventually_ge_atTop 1, eventually_window, eventually_width, eventually_level_le,
    eventually_separation, eventually_log_level, eventually_arc_errors, eventually_energy_margin]
    with X hx hw hl hk hs hlog he hm
  have hh : 0 < width X := by omega
  have h := he hh (hk.trans (show width X ≤ shift X + width X by omega)) hw.2.1 hw.2.2 (level_le_radius hx)
  exact replace_square hh hw.2.2.le (radius_pos hx).le hs.1 hlog.1
    ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hm)

/-- The factor `1/φ(q)` is needed twice in the tail estimate. -/
theorem amplitude_le (q : ℕ) : ‖amplitude q‖ ≤ 1 / (q.totient : ℝ) := by
  rw [amplitude, norm_div, Complex.norm_natCast, Complex.norm_intCast]
  exact div_le_div_of_nonneg_right (by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))) (by positivity)

private theorem one_tail {H : ℕ} (hh : 0 < H) {V : ℝ} (d m q a : ℕ) (hu : 1 ≤ V / q) :
    ‖project H m (arc H V (q, a)) (approx d H (q, a)) -
      project H m (range (5 * H)) (approx d H (q, a))‖ ≤
        (1 / (q.totient : ℝ)) ^ 2 * (H / (V / q)) := by
  let θ := circOffset (5 * H) q a
  let T := (range (5 * H)).filter fun r => V / q / H < |θ r|
  let f := approx d H (q, a)
  have he : project H m (arc H V (q, a)) f + project H m T f =
      project H m (range (5 * H)) f := by
    unfold project T arc
    rw [← mul_add]
    simp only [θ, ← not_le]
    rw [sum_filter_add_sum_filter_not]
  rw [← he, norm_sub_rev, add_sub_cancel_left, project, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  have ht : 1 / ((5 * H : ℕ) : ℝ) * ∑ r ∈ T, ‖dyadicIntervalGridSum H (θ r)‖ ^ 2 ≤ H / (V / q) :=
    sum_tail_dyadicIntervalGridSum_sq_le rfl hh hu ((a : ℝ) / q)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hn (r : ℕ) : ‖f r ^ 2 * ex (-((m : ℝ) * r / (5 * H : ℕ)))‖ =
      ‖amplitude q‖ ^ 2 * ‖dyadicIntervalGridSum H (θ r)‖ ^ 2 := by
    simp only [f, approx, θ, norm_mul, norm_pow, norm_ex, one_mul, mul_one, mul_pow]
  simp only [hn, ← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (amplitude_le q) 2) ht
    (by positivity) (sq_nonneg _)

private theorem tails {H K : ℕ} {V : ℝ} (hh : 0 < H) (hv : 0 < V) (hk : (K : ℝ) ≤ V)
    (d m : ℕ) :
    ‖(∑ c ∈ fareyCenters K, project H m (arc H V c) (approx d H c)) -
      ∑ c ∈ fareyCenters K, project H m (range (5 * H)) (approx d H c)‖ ≤
        (H : ℝ) * (K / V * (4 * (1 + Real.log K))) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_centers, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (RHTower.Sieve.sum_inv_totient_le K)
    (by positivity : 0 ≤ (H : ℝ) * (K / V)))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq, hqk⟩ := mem_Icc.mp hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hqk' : (q : ℝ) ≤ K := Nat.cast_le.mpr hqk
  have hu : 1 ≤ V / q := (one_le_div hq').mpr (hqk'.trans hk)
  refine (sum_le_sum (fun a _ => one_tail hh d m q a hu)).trans ?_
  rw [sum_const, card_nums, nsmul_eq_mul]
  calc
    _ = (H : ℝ) * (q / V) * (1 / (q.totient : ℝ)) := by field_simp
    _ ≤ _ := by gcongr

private theorem complete_center {H m : ℕ} (hh : 0 < H) (hm : m < 5 * H) (d q a : ℕ) :
    project H m (range (5 * H)) (approx d H (q, a)) =
      (dyadicTentCount H m : ℂ) * (amplitude q ^ 2 *
        ex (-((a : ℝ) * ((m + 2 * d : ℕ) : ℝ) / q))) := by
  have ht := sum_dyadicIntervalGridSum_sq_eq (show 4 * H < 5 * H by omega) hm ((a : ℝ) / q)
  rw [project, ← ht, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  have he : ex (-((a : ℝ) * d / q)) ^ 2 * ex (-((m : ℝ) * r / (5 * H : ℕ))) =
      ex (-((m : ℝ) * ((r : ℝ) / (5 * H : ℕ) - (a : ℝ) / q))) *
        ex (-((a : ℝ) * ((m + 2 * d : ℕ) : ℝ) / q)) := by
    rw [sq, ← ex_add, ← ex_add, ← ex_add]
    congr 1
    push_cast
    ring
  simp only [approx, mul_pow, dyadicIntervalGridSum_circOffset]
  linear_combination (amplitude q ^ 2 *
    dyadicIntervalGridSum H ((r : ℝ) / (5 * H : ℕ) - (a : ℝ) / q) ^ 2) * he

private theorem complete_model {H m : ℕ} (hh : 0 < H) (hm : m < 5 * H) (K d : ℕ) :
    (∑ c ∈ fareyCenters K, project H m (range (5 * H)) (approx d H c)).re =
      (dyadicTentCount H m : ℝ) *
        (∑ q ∈ Icc 1 K, amplitude q ^ 2 * ramanujanSum q (m + 2 * d)).re := by
  rw [← Complex.re_ofReal_mul, sum_centers, Complex.ofReal_natCast, mul_sum]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [ramanujanSum, mul_sum, mul_sum]
  exact sum_congr rfl fun a _ => complete_center hh hm d q a

/-- Positive major contribution for every even target in the terminal
interval. The singular series is retained with a relative loss of 0.5%. -/
theorem eventually_major :
    ∀ᶠ X : ℕ in atTop, ∀ {m : ℕ}, 3 * width X - width X / 1000 ≤ m →
      m ≤ 3 * width X + 1 → Even (m + 2 * shift X) → m + 2 * shift X ≤ X →
      995 / 1000 * (width X : ℝ) * singularSeries (m + 2 * shift X) ≤
        (project (width X) m (major (width X) (level X) (radius X))
          (signal (shift X) (width X))).re := by
  filter_upwards [eventually_ge_atTop 1, eventually_long_window, eventually_level,
    eventually_relative_density, eventually_replace_square, eventually_tail_margin]
    with X hx hw hk hs hnear htail
  intro m hm hm' he hx'
  have hh : 0 < width X := by omega
  have hm2 : 2 ≤ m + 2 * shift X := by omega
  have hd : 1 ≤ singularSeries (m + 2 * shift X) := by
    linarith only [density_minimum he hm2]
  have hk' : (X : ℝ) ^ (1 / 8 : ℝ) ≤ level X :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)).trans hk.1
  have hc := mul_le_mul (terminal_overlap hw.1 hm hm') (hs hk' he hm2 hx')
    (mul_nonneg (by norm_num) (zero_le_one.trans hd)) (Nat.cast_nonneg _)
  rw [← complete_model hh (by omega : m < 5 * width X)] at hc
  have ht := (tails hh (radius_pos hx) (level_le_radius hx) (shift X) m).trans
    (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (width X)))
  have h₁ := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hnear m))
  have h₂ := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ht)
  rw [Complex.sub_re] at h₁ h₂
  have hh' := le_mul_of_one_le_right (Nat.cast_nonneg (width X)) hd
  linarith only [hc, h₁, h₂, hh', Nat.cast_nonneg (α := ℝ) (width X)]

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
