import GaloisForLFunctions.goldbach.CircleMethod.MaximalIntervalGoldbach

/-!
# From translated grid coefficients to distinct almost equal primes

On a grid of size `5H` no two sums in `(2H,4H]` can alias. Retain
only complementary indices inside the interval and remove at most one
diagonal representation. Each remaining unordered pair costs two terms.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Finset
open GaloisForLFunctions.LogarithmicChowla Intervals
open scoped Classical

noncomputable section
set_option autoImplicit false

private theorem pair_phase {H m n k : ℕ} (hh : 0 < H) (hm : m < 5 * H)
    (hn : n ≤ 2 * H) (hk : k ≤ 2 * H) (w : ℕ → ℂ) :
    ∑ r ∈ range (5 * H),
      w n * ex ((n : ℝ) * r / (5 * H : ℕ)) *
        (w k * ex ((k : ℝ) * r / (5 * H : ℕ))) * ex (-((m : ℝ) * r / (5 * H : ℕ))) =
      if n + k = m then ((5 * H : ℕ) : ℂ) * (w n * w k) else 0 := by
  let z : ℤ := (n : ℤ) + k - m
  have hz : |z| < ((5 * H : ℕ) : ℤ) := by
    rw [abs_lt]
    unfold z
    omega
  have he (r : ℕ) :
      ex ((n : ℝ) * r / (5 * H : ℕ)) * ex ((k : ℝ) * r / (5 * H : ℕ)) *
        ex (-((m : ℝ) * r / (5 * H : ℕ))) = ex ((z : ℝ) * r / (5 * H : ℕ)) := by
    rw [← ex_add, ← ex_add]
    congr 1
    unfold z
    push_cast
    ring
  calc
    _ = ∑ r ∈ range (5 * H), w n * w k * ex ((z : ℝ) * r / (5 * H : ℕ)) := by
      exact sum_congr rfl fun r _ => by rw [← he]; ring
    _ = _ := by
      rw [← mul_sum, sum_ex_mul_div (by omega) hz, show z = 0 ↔ n + k = m by unfold z; omega]
      split_ifs
      · exact mul_comm _ _
      · exact mul_zero _

/-- Inversion on the whole grid, including the two edges of the tent. -/
private theorem convolution {H m : ℕ} (hh : 0 < H) (hm : m < 5 * H)
    (hlo : 2 * H ≤ m) (w : ℕ → ℂ) :
    coeff (5 * H) m (fun r => grid w (5 * H) H (2 * H) r ^ 2) =
      ∑ n ∈ Ioc H (2 * H), if m - n ∈ Ioc H (2 * H) then w n * w (m - n) else 0 := by
  have hr : ((5 * H : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 5 * H ≠ 0 by omega)
  unfold coeff
  conv_lhs =>
    rhs
    simp only [grid, sq, sum_mul_sum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' := (mem_Ioc.mp hn).2
  rw [sum_comm]
  have he (k : ℕ) : n + k = m ↔ m - n = k := by omega
  rw [sum_congr rfl (fun k hk => pair_phase hh hm hn' (mem_Ioc.mp hk).2 w)]
  simp only [he]
  rw [sum_ite_eq]
  split_ifs
  · rw [← mul_assoc, one_div, inv_mul_cancel₀ hr, one_mul]
  · rw [mul_zero]

/-- Indices of ordered prime representations on the shifted interval. -/
private def pairs (d H m : ℕ) : Finset ℕ :=
  (Ioc H (2 * H)).filter fun n => m - n ∈ Ioc H (2 * H) ∧
    (d + n).Prime ∧ (d + (m - n)).Prime

private theorem weighted_pairs {H m : ℕ} (hh : 0 < H) (hm : m < 5 * H)
    (hlo : 2 * H ≤ m) (d : ℕ) :
    (coeff (5 * H) m (fun r => grid (fun n => prime (d + n)) (5 * H) H (2 * H) r ^ 2)).re =
      ∑ n ∈ pairs d H m, Real.log (d + n : ℕ) * Real.log (d + (m - n) : ℕ) := by
  rw [convolution hh hm hlo]
  have he : ∑ n ∈ Ioc H (2 * H), (if m - n ∈ Ioc H (2 * H) then
      prime (d + n) * prime (d + (m - n)) else 0) =
      ((∑ n ∈ pairs d H m, Real.log (d + n : ℕ) * Real.log (d + (m - n) : ℕ) : ℝ) : ℂ) := by
    rw [pairs, sum_filter, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : m - n ∈ Ioc H (2 * H)
    · by_cases hp : (d + n).Prime <;> by_cases hq : (d + (m - n)).Prime <;>
        simp [prime, h, hp, hq]
    · simp [h]
  rw [he, Complex.ofReal_re]

private theorem pairs_card {H m d M : ℕ} (hlo : 2 * H ≤ m) (hM : m + 2 * d = M)
    (hg : (H : ℝ) ≤ (M : ℝ) ^ (1 - 1 / 25000 : ℝ)) :
    (pairs d H m).card ≤ 2 * (closePrimes M).card + 1 := by
  let S := closePrimes M
  let T := S.image (M - ·)
  have hs : (pairs d H m).card ≤ ((S ∪ T) ∪ {M / 2}).card := by
    refine card_le_card_of_injOn (d + ·) ?_ (fun i _ j _ e => by change d + i = d + j at e; omega)
    intro n hn
    change d + n ∈ (S ∪ T) ∪ {M / 2}
    obtain ⟨hn, hk, hp, hq⟩ := mem_filter.mp hn
    rw [mem_Ioc] at hn hk
    rcases lt_trichotomy (d + n) (d + (m - n)) with h | h | h
    · refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ?_)))
      have hq' : M - (d + n) = d + (m - n) := by omega
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ?_⟩
      rw [hq']
      exact ⟨hq, h, (Nat.cast_le.mpr (by omega)).trans hg⟩
    · exact mem_union.mpr (Or.inr (mem_singleton.mpr (by omega)))
    · refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ?_)))
      have hp' : M - (d + (m - n)) = d + n := by omega
      refine mem_image.mpr ⟨d + (m - n), mem_filter.mpr ⟨mem_range.mpr (by omega), hq, ?_⟩, hp'⟩
      rw [hp']
      exact ⟨hp, h, (Nat.cast_le.mpr (by omega)).trans hg⟩
  have hcard := hs.trans (card_union_le _ _)
  rw [card_singleton] at hcard
  have ht : T.card ≤ S.card := card_image_le
  have hu := card_union_le S T
  change _ ≤ 2 * S.card + 1
  omega

/-- Upper bound for the full coefficient in terms of the count of
distinct unordered pairs, with one possible diagonal. -/
theorem full_coefficient_le {H m d M : ℕ} (hh : 0 < H) (hm : m < 5 * H) (hlo : 2 * H ≤ m)
    (hM : m + 2 * d = M) (hg : (H : ℝ) ≤ (M : ℝ) ^ (1 - 1 / 25000 : ℝ)) :
    (coeff (5 * H) m (fun r => grid (fun n => prime (d + n)) (5 * H) H (2 * H) r ^ 2)).re ≤
      (2 * ((closePrimes M).card : ℝ) + 1) * Real.log M ^ 2 := by
  rw [weighted_pairs hh hm hlo]
  have hlog (p : ℕ) (hp : 0 < p) (hp' : p ≤ M) : Real.log p ≤ Real.log M :=
    Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hp')
  calc
    _ ≤ ∑ _n ∈ pairs d H m, Real.log M ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn, _, hp, hq⟩ := mem_filter.mp hn
      rw [mem_Ioc] at hn
      rw [sq]
      exact mul_le_mul (hlog _ hp.pos (by omega)) (hlog _ hq.pos (by omega))
        (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast pairs_card hlo hM hg) (sq_nonneg _)

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
