import GaloisForLFunctions.goldbach.CircleMethod.ShortGridNumerators
import GaloisForLFunctions.RHTower.Sieve.ReciprocalTotientLogBound

/-!
# Major-arc error energy on the short grid

At denominator `q` the arc width is `U/H` with `U = V/q`. In Abel's
formula retain the Fourier sum of the prefixes until after squaring.
Parseval in the grid frequency removes a whole factor `U` from the
integrated error. Parseval in the numerator then leaves a harmonic sum
over denominators.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Finset Filter
open GaloisForLFunctions.LogarithmicChowla GaloisForLFunctions.PrimeExponentialSums
open Intervals
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- Prime grid on `(d+H,d+2H]`, translated back by `d`. -/
def signal (d H r : ℕ) : ℂ := grid (fun n => prime (d + n)) (5 * H) H (2 * H) r

/-- The circular major arc about `a/q`. -/
def arc (H : ℕ) (V : ℝ) (c : ℕ × ℕ) : Finset ℕ :=
  (range (5 * H)).filter fun r => |circOffset (5 * H) c.1 c.2 r| ≤ V / c.1 / H

def major (H K : ℕ) (V : ℝ) : Finset ℕ :=
  (fareyCenters K).biUnion (arc H V)

/-- The translation contributes a phase at the rational center. -/
def approx (d H : ℕ) (c : ℕ × ℕ) (r : ℕ) : ℂ :=
  ex (-((c.2 : ℝ) * d / c.1)) * (amplitude c.1 *
    dyadicIntervalGridSum H (circOffset (5 * H) c.1 c.2 r))

theorem arc_subset (H : ℕ) (V : ℝ) (c : ℕ × ℕ) : arc H V c ⊆ range (5 * H) :=
  filter_subset _ _

theorem major_subset (H K : ℕ) (V : ℝ) : major H K V ⊆ range (5 * H) := by
  intro r hr
  obtain ⟨c, _, hc⟩ := mem_biUnion.mp hr
  exact arc_subset H V c hc

theorem center_mem {K : ℕ} {c : ℕ × ℕ} (hc : c ∈ fareyCenters K) :
    0 < c.1 ∧ c.1 ≤ K ∧ c.2 ∈ nums c.1 := by
  have hq := mem_Icc.mp (mem_product.mp (mem_filter.mp hc).1).1
  have ha := (mem_filter.mp hc).2
  exact ⟨hq.1, hq.2, mem_filter.mpr ⟨mem_range.mpr ha.1, ha.2⟩⟩

theorem disjoint_arcs {H K : ℕ} {V : ℝ} (hh : 0 < H) (hv : 0 ≤ V)
    (hd : 2 * (K : ℝ) ^ 2 * V < H) :
    (↑(fareyCenters K) : Set (ℕ × ℕ)).PairwiseDisjoint (arc H V) := by
  have hs (c : ℕ × ℕ) (hc : c ∈ fareyCenters K) :
      arc H V c ⊆ (range (5 * H)).filter (fun r => |circOffset (5 * H) c.1 c.2 r| ≤ V / H) := by
    intro r hr
    obtain ⟨hr, hb⟩ := mem_filter.mp hr
    have hq : (1 : ℝ) ≤ c.1 := by exact_mod_cast (center_mem hc).1
    exact mem_filter.mpr ⟨hr, hb.trans
      (div_le_div_of_nonneg_right (div_le_self hv hq) (by positivity))⟩
  intro c hc b hb hne
  exact (disjoint_innerMajorArc (R := 5 * H) hh hd hc hb hne).mono (hs c hc) (hs b hb)

/-- Separate the phase of the translation from the small real offset. -/
theorem rotate_signal (d H q a r : ℕ) :
    ex ((a : ℝ) * d / q) * signal d H r =
      ∑ n ∈ Ioc H (2 * H), rational q a (d + n) *
        ex ((n : ℝ) * circOffset (5 * H) q a r) := by
  unfold signal grid
  rw [mul_sum]
  obtain ⟨m, hm⟩ := eq_int_add_fractSym ((r : ℝ) / (5 * H : ℕ) - (a : ℝ) / q)
  refine sum_congr rfl fun n _ => ?_
  have he : ex ((n : ℝ) * r / (5 * H : ℕ)) =
      ex ((n : ℝ) * ((a : ℝ) / q + circOffset (5 * H) q a r)) := by
    rw [mul_div_assoc]
    exact ex_natCast_mul_of_eq_add_int n m (by unfold circOffset; linarith only [hm])
  rw [he, rational, mul_left_comm, mul_assoc (prime _), ← ex_add, ← ex_add, Nat.cast_add]
  congr 2
  ring

theorem norm_error (d H q a r : ℕ) :
    ‖signal d H r - approx d H (q, a) r‖ =
      ‖∑ n ∈ Ioc H (2 * H), residual d q a n *
        ex ((n : ℝ) * circOffset (5 * H) q a r)‖ := by
  have h (z : ℂ) : ‖z‖ = ‖ex ((a : ℝ) * d / q) * z‖ := by rw [norm_mul, norm_ex, one_mul]
  rw [h (signal d H r - approx d H (q, a) r), mul_sub, rotate_signal, approx,
    ← mul_assoc (ex ((a : ℝ) * d / q)), ← ex_add, add_neg_cancel, ex_zero, one_mul]
  simp only [dyadicIntervalGridSum, mul_sum, residual, sub_mul, sum_sub_distrib]

private def twistedGrid (H q a : ℕ) (w : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ t ∈ Ico H (2 * H), w t * ex ((t : ℝ) * circOffset (5 * H) q a r)

private theorem twisted_energy {H : ℕ} (hh : 0 < H) (q a : ℕ) (w : ℕ → ℂ) :
    ∑ r ∈ range (5 * H), ‖twistedGrid H q a w r‖ ^ 2 =
      (5 * (H : ℝ)) * ∑ t ∈ Ico H (2 * H), ‖w t‖ ^ 2 := by
  let u := fun t : ℕ => if H ≤ t then w t * ex (-((t : ℝ) * ((a : ℝ) / q))) else 0
  have hs : Ico H (2 * H) = (range (2 * H)).filter (H ≤ ·) := by
    ext t
    simp only [mem_Ico, mem_filter, mem_range, and_comm]
  have he (r : ℕ) : twistedGrid H q a w r =
      ∑ t ∈ range (2 * H), u t * ex ((t : ℝ) * r / (5 * H : ℕ)) := by
    obtain ⟨m, hm⟩ := eq_int_add_fractSym ((r : ℝ) / (5 * H : ℕ) - (a : ℝ) / q)
    simp only [twistedGrid, hs, sum_filter, u, ite_mul, zero_mul]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : H ≤ t
    · rw [if_pos ht, if_pos ht, mul_assoc, ← ex_add,
        show -((t : ℝ) * ((a : ℝ) / q)) + t * r / (5 * H : ℕ) =
          t * ((r : ℝ) / (5 * H : ℕ) - (a : ℝ) / q) by ring]
      exact congrArg (w t * ·) (ex_natCast_mul_of_eq_add_int t m (by
        unfold circOffset; linarith only [hm])).symm
    · rw [if_neg ht, if_neg ht]
  have hu : ∑ t ∈ range (2 * H), Complex.normSq (u t) =
      ∑ t ∈ Ico H (2 * H), ‖w t‖ ^ 2 := by
    rw [hs, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : H ≤ t <;> simp [u, ht, Complex.normSq_eq_norm_sq, norm_ex]
  simp only [he, ← Complex.normSq_eq_norm_sq]
  rw [sum_normSq_eq (by omega : 0 < 5 * H) (by omega : 2 * H ≤ 5 * H), hu,
    Nat.cast_mul, Nat.cast_ofNat]
  simp only [Complex.normSq_eq_norm_sq]

private def partialSum (d H q a t : ℕ) : ℂ := ∑ n ∈ Ioc H t, residual d q a n

private theorem abel_identity (d H q a r : ℕ) :
    ‖signal d H r - approx d H (q, a) r‖ =
      ‖partialSum d H q a (2 * H) *
        ex (((2 * H : ℕ) : ℝ) * circOffset (5 * H) q a r) -
        (ex (circOffset (5 * H) q a r) - 1) * twistedGrid H q a (partialSum d H q a) r‖ := by
  rw [norm_error, sum_Ioc_mul_eq_abel (residual d q a)
    (fun n => ex ((n : ℝ) * circOffset (5 * H) q a r)) H (2 * H) (by omega)]
  unfold twistedGrid partialSum
  rw [mul_sum]
  congr 2
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ex_add]
  ring

theorem phase_step (θ : ℝ) : ‖ex θ - 1‖ ≤ 8 * |θ| := by
  have hb := norm_ex_add_sub_le 0 θ
  rw [zero_add, ex_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _))

private theorem abel_pointwise {H q a r : ℕ} {V : ℝ} (d : ℕ) (hr : r ∈ arc H V (q, a)) :
    ‖signal d H r - approx d H (q, a) r‖ ^ 2 ≤
      2 * ‖partialSum d H q a (2 * H)‖ ^ 2 +
        2 * (8 * (V / q / H)) ^ 2 * ‖twistedGrid H q a (partialSum d H q a) r‖ ^ 2 := by
  have ht : |circOffset (5 * H) q a r| ≤ V / q / H := (mem_filter.mp hr).2
  rw [abel_identity]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [norm_mul, norm_ex, mul_one, norm_mul]
  refine add_sq_le.trans ?_
  rw [mul_add, mul_pow, mul_assoc (2 : ℝ) ((8 * _) ^ 2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((phase_step _).trans (mul_le_mul_of_nonneg_left ht (by norm_num))) 2)
        (sq_nonneg _)) (by norm_num))

private theorem center_energy {H : ℕ} (hh : 0 < H) {V : ℝ} (d q a : ℕ) (hu : 1 ≤ V / q) :
    ∑ r ∈ arc H V (q, a), ‖signal d H r - approx d H (q, a) r‖ ^ 2 ≤
      22 * (V / q) * ‖partialSum d H q a (2 * H)‖ ^ 2 +
      2 * (8 * (V / q / H)) ^ 2 * (5 * (H : ℝ) *
        ∑ t ∈ Ico H (2 * H), ‖partialSum d H q a t‖ ^ 2) := by
  have hcard : ((arc H V (q, a)).card : ℝ) ≤ 11 * (V / q) :=
    (card_innerMajorArc_le rfl hh (zero_le_one.trans hu) q a).trans (by linarith only [hu])
  refine (sum_le_sum (fun r hr => abel_pointwise d hr)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← twisted_energy hh q a]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (arc_subset H V (q, a)) (fun _ _ _ => sq_nonneg _))
    (by positivity))
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

private theorem energy_algebra {H q V B : ℝ} (hh : 0 < H) (hq : 0 < q) (hu : 1 ≤ V / q) :
    22 * (V / q) * (q * B ^ 2) +
      2 * (8 * (V / q / H)) ^ 2 * (5 * H * (H * (q * B ^ 2))) ≤
      662 * V ^ 2 * B ^ 2 * (1 / q) := by
  have hu' : V / q ≤ (V / q) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans hu) hu
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu' (by norm_num : (0 : ℝ) ≤ 22)) (by positivity)) le_rfl).trans_eq ?_
  field_simp
  ring

private theorem eventually_denominator :
    ∀ᶠ X : ℕ in atTop, ∀ {d H q : ℕ} {V : ℝ}, 0 < H → 0 < q → q ≤ d + H →
      4294967296 ≤ d + H → d + 2 * H < X → 1 ≤ V / q →
      ∑ a ∈ nums q, ∑ r ∈ arc H V (q, a), ‖signal d H r - approx d H (q, a) r‖ ^ 2 ≤
        662 * V ^ 2 * err X ^ 2 * (1 / (q : ℝ)) := by
  filter_upwards [eventually_numerators] with X hX
  intro d H q V hh hq ha hA hb hu
  have hu0 := zero_lt_one.trans_le hu
  have ht (t : ℕ) (ht : H ≤ t) (ht' : t ≤ 2 * H) :
      ∑ a ∈ nums q, ‖partialSum d H q a t‖ ^ 2 ≤ (q : ℝ) * err X ^ 2 :=
    hX hq ha hA ht (by omega)
  have hp : ∑ a ∈ nums q, ∑ t ∈ Ico H (2 * H), ‖partialSum d H q a t‖ ^ 2 ≤
      (H : ℝ) * ((q : ℝ) * err X ^ 2) := by
    rw [sum_comm]
    refine (sum_le_sum (fun t h => ht t (mem_Ico.mp h).1 (mem_Ico.mp h).2.le)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * H - H = H by omega]
  refine (sum_le_sum (fun a _ => center_energy hh d q a hu)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (ht (2 * H) (by omega) le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity))
      (by positivity))).trans ?_
  exact energy_algebra (Nat.cast_pos.mpr hh) (Nat.cast_pos.mpr hq) hu

/-- Energy of all local errors, with only a logarithmic modulus loss. -/
theorem eventually_arc_errors :
    ∀ᶠ X : ℕ in atTop, ∀ {d H K : ℕ} {V : ℝ}, 0 < H → K ≤ d + H →
      4294967296 ≤ d + H → d + 2 * H < X → K ≤ V →
      ∑ c ∈ fareyCenters K, ∑ r ∈ arc H V c, ‖signal d H r - approx d H c r‖ ^ 2 ≤
        662 * V ^ 2 * err X ^ 2 * (4 * (1 + Real.log K)) := by
  filter_upwards [eventually_denominator] with X hX
  intro d H K V hh hk hA hb hv
  rw [sum_centers]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (RHTower.Sieve.sum_inv_totient_le K)
    (by positivity : 0 ≤ 662 * V ^ 2 * err X ^ 2))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq, hqk⟩ := mem_Icc.mp hq
  have hu : 1 ≤ V / q := (one_le_div (Nat.cast_pos.mpr hq)).mpr ((Nat.cast_le.mpr hqk).trans hv)
  exact (hX hh hq (hqk.trans hk) hA hb hu).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
      (Nat.cast_le.mpr (Nat.totient_le q))) (by positivity))

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
