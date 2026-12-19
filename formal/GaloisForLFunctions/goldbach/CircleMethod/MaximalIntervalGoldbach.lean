import GaloisForLFunctions.goldbach.CircleMethod.IntervalMeanSquare
import GaloisForLFunctions.goldbach.OddCharacters.AlmostAllChiralCancellation

/-!
# Simultaneous sharp intervals for binary Goldbach

For all but `O(X^(4999/5000))` even targets up to `X`, the log-weighted
Hardy–Littlewood estimate holds on **every** interval of first summands
in the central quarter. In particular the endpoints can depend on the target.
Intervals of length at least `M^(1-1/20000)` contain at least their length
divided by `4 log² M` admissible primes.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.Intervals

open Finset Filter
open GaloisForLFunctions.Goldbach.LiLiu
open GaloisForLFunctions.PrimeExponentialSums
open RHTower.Sieve
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- One assertion per even target, with no dependence of the exceptional set
on the interval. The second inequality counts genuine prime representations. -/
def Good (M : ℕ) : Prop :=
  ∀ A B : ℕ, 3 * M ≤ 8 * A → A ≤ B → 8 * B ≤ 5 * M →
    |mass M A B - ((B - A : ℕ) : ℝ) * singularSeries M| ≤
      (M : ℝ) ^ (1 - 1 / 16000 : ℝ) + ((B - A : ℕ) : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) ∧
    ((M : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤ ((B - A : ℕ) : ℝ) →
      ((B - A : ℕ) : ℝ) / (4 * Real.log M ^ 2) ≤ ((firstPrimes M A B).card : ℝ))

/-- The factor two pays for the two endpoints of an interval. -/
private def maxError (N M : ℕ) : ℝ :=
  2 * maxDev (prefixError N M) (Nat.log 2 N + 1) 0

private theorem eventually_maximal :
    ∀ᶠ N : ℕ in atTop, ∑ M ∈ range (5 * N), maxError N M ^ 2 ≤
      576000 * Real.log N ^ 4 * (N : ℝ) ^ (3 - 1 / 3000 : ℝ) := by
  filter_upwards [eventually_discrepancy_square, eventually_ge_atTop 3] with N h hn
  let J := Nat.log 2 N + 1
  have hx : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hj : (J : ℝ) + 1 ≤ 5 * Real.log N := by
    unfold J
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [nat_log_two_add_one_le (show 2 ≤ N by omega), one_le_log_of_three_le hn]
  have hj' : (2 : ℝ) ^ J ≤ 2 * N := by
    have he : 2 ^ J ≤ 2 * N := by
      unfold J
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast he
  have hL := log_two_mul_le hn
  have hL0 := Real.log_natCast_nonneg (2 * N)
  have hh := sum_maxDev_sq_le (by positivity) h J
  unfold maxError
  simp only [mul_pow, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  calc
    _ ≤ (2 : ℝ) ^ 2 * ((5 * Real.log N) ^ 2 *
          (720 * (N : ℝ) ^ (2 - 1 / 3000 : ℝ) * (2 * Real.log N) ^ 2 * (2 * N))) := by
        have := Real.log_natCast_nonneg N
        gcongr
    _ = _ := by
      rw [show (3 - 1 / 3000 : ℝ) = (2 - 1 / 3000) + 1 by norm_num,
        Real.rpow_add hx, Real.rpow_one]
      ring

/-- The bad set at a dyadic scale includes all failures of the maximal bound,
before imposing any parity or centrality restriction on the target. -/
private def bad (N : ℕ) : Finset ℕ :=
  (range (5 * N)).filter fun M => (N : ℝ) ^ (1 - 1 / 16000 : ℝ) < maxError N M

private theorem eventually_bad_card :
    ∀ᶠ N : ℕ in atTop, ((bad N).card : ℝ) ≤ (N : ℝ) ^ (4999 / 5000 : ℝ) := by
  filter_upwards [eventually_maximal, eventually_ge_atTop 1,
    eventually_log_pow_le 4 (show (0 : ℝ) < 1 / 120000 by norm_num)
      (show (0 : ℝ) < 1 / 576000 by norm_num)] with N h hn hl
  have hx : (0 : ℝ) < N := by exact_mod_cast hn
  have hl' : 576000 * Real.log N ^ 4 ≤ (N : ℝ) ^ (1 / 120000 : ℝ) :=
    by linarith only [hl]
  apply le_of_mul_le_mul_right _ (by positivity :
    0 < ((N : ℝ) ^ (1 - 1 / 16000 : ℝ)) ^ 2)
  calc
    _ = ∑ _M ∈ bad N, ((N : ℝ) ^ (1 - 1 / 16000 : ℝ)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ M ∈ bad N, maxError N M ^ 2 :=
      sum_le_sum fun M hM => pow_le_pow_left₀ (by positivity) (mem_filter.mp hM).2.le 2
    _ ≤ ∑ M ∈ range (5 * N), maxError N M ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (N : ℝ) ^ (1 / 120000 : ℝ) * (N : ℝ) ^ (3 - 1 / 3000 : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hl' (by positivity))
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num

private theorem mass_le {M A B : ℕ} (hb : B ≤ M) :
    mass M A B ≤ ((firstPrimes M A B).card : ℝ) * Real.log M ^ 2 := by
  calc
    _ ≤ ∑ _p ∈ firstPrimes M A B, Real.log M ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp hp
      have hle := (mem_Ioc.mp hi).2.trans hb
      rw [sq]
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr h₁.pos) (Nat.cast_le.mpr hle))
        (Real.log_le_log (Nat.cast_pos.mpr h₂.pos) (Nat.cast_le.mpr (Nat.sub_le _ _)))
        (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem truncation :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, Even M → 2 ≤ M → M ≤ 4 * N →
      1 / 2 ≤ truncated N M ∧
      |truncated N M - singularSeries M| ≤ (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
  obtain ⟨N₀, h₀⟩ := exists_truncated_singular_series_ge_half
  obtain ⟨N₁, h₁⟩ := OddCharacters.exists_abs_truncatedRamanujan_sub_singularSeries_le
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁, eventually_ge_atTop 1,
    eventually_pow_ge 4 (show (0 : ℝ) < 1 / 35000 - 1 / 40000 by norm_num)]
    with N hn₀ hn₁ hn hpow
  intro M he hm hu
  have hx : (0 : ℝ) < N := by exact_mod_cast hn
  have ht : (M : ℝ) ^ (1 / 40000 : ℝ) ≤ (N : ℝ) ^ (1 / 35000 : ℝ) := by
    calc
      _ ≤ (4 * (N : ℝ)) ^ (1 / 40000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)
      _ ≤ 4 * (N : ℝ) ^ (1 / 40000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hx.le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
          (by norm_num)) (by positivity)
      _ ≤ _ := by
        rw [Real.rpow_sub hx] at hpow
        exact (le_div_iff₀ (by positivity)).mp hpow
  unfold truncated cutoff amplitude
  simp only [div_pow]
  refine ⟨h₀ N hn₀ M he hm hu, (h₁ N hn₁ M he hm hu).trans ?_⟩
  have hy : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) ht

private theorem count_of_discrepancy {M A B : ℕ} (hm : 2 ≤ M) (hb : B ≤ M)
    (hpow : 4 ≤ (M : ℝ) ^ (1 / 16000 - 1 / 20000 : ℝ))
    {S : ℝ} (hs : 1 / 2 ≤ S)
    (h : |mass M A B - ((B - A : ℕ) : ℝ) * S| ≤ (M : ℝ) ^ (1 - 1 / 16000 : ℝ))
    (hl : (M : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤ ((B - A : ℕ) : ℝ)) :
    ((B - A : ℕ) : ℝ) / (4 * Real.log M ^ 2) ≤ ((firstPrimes M A B).card : ℝ) := by
  have hy : (1 : ℝ) < M := by exact_mod_cast hm
  have hy0 := zero_lt_one.trans hy
  have ht : 4 * (M : ℝ) ^ (1 - 1 / 16000 : ℝ) ≤ ((B - A : ℕ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_
    rw [← Real.rpow_add hy0,
      show (1 / 16000 - 1 / 20000 : ℝ) + (1 - 1 / 16000) = 1 - 1 / 20000 by norm_num]
    exact hl
  have hlog := Real.log_pos hy
  rw [div_le_iff₀ (by positivity)]
  linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (B - A)),
    ht, mass_le (A := A) hb]

private theorem eventually_good :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, Even M → 8 * N < 3 * M → 5 * M ≤ 16 * N →
      M ∉ bad N → Good M := by
  filter_upwards [truncation, eventually_ge_atTop 2,
    eventually_pow_ge 4 (show (0 : ℝ) < 1 / 16000 - 1 / 20000 by norm_num)]
    with N ht hn hp
  intro M he hlo hhi hgood A B ha hab hb
  have hnm : N ≤ M := by omega
  have hm : 2 ≤ M := by omega
  have hb' : B ≤ M := by omega
  have he' : maxError N M ≤ (N : ℝ) ^ (1 - 1 / 16000 : ℝ) :=
    le_of_not_gt fun h => hgood (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
  have hvalid : ∀ p ∈ Ioc A B, M - p ∈ Ioc N (2 * N) := by
    intro p h
    rw [mem_Ioc] at h ⊢
    omega
  have hd : |mass M A B - ((B - A : ℕ) : ℝ) * truncated N M| ≤
      (M : ℝ) ^ (1 - 1 / 16000 : ℝ) := by
    rw [← discrepancy_eq (by omega : 0 < N) (by omega) (by omega) hb' hvalid]
    refine (abs_discrepancy_le M (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
      (by omega) hab (by omega)).trans (he'.trans ?_)
    exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hnm) (by norm_num)
  obtain ⟨hs, hs'⟩ := ht M he hm (by omega)
  have hp' : 4 ≤ (M : ℝ) ^ (1 / 16000 - 1 / 20000 : ℝ) :=
    hp.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hnm) (by norm_num))
  refine ⟨?_, count_of_discrepancy hm hb' hp' hs hd⟩
  refine (abs_sub_le _ (((B - A : ℕ) : ℝ) * truncated N M) _).trans (add_le_add hd ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)

/-- **Simultaneous interval Hardy–Littlewood theorem.** All central intervals
satisfy the estimates in `Good` with the same exceptional set of even targets. -/
theorem exists_maximal_interval_exceptional_set :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M => Even M ∧ ¬Good M)).card : ℝ) ≤
        C * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_good.and eventually_bad_card)
  let a : ℝ := 4999 / 5000
  have ha : 0 < a := by unfold a; norm_num
  let d := (11 / 12 : ℝ) ^ a
  have hd : d < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 11 / 12)
      (by norm_num : (11 / 12 : ℝ) < 1) ha
  let C := (3 * (T : ℝ) + 100) / (1 - d)
  have hd0 : 0 < 1 - d := sub_pos.mpr hd
  have hc : 3 * (T : ℝ) + 100 ≤ C := by
    unfold C
    rw [le_div_iff₀ hd0]
    have h0 : 0 ≤ d := by unfold d; positivity
    exact mul_le_of_le_one_right (by positivity) (by linarith only [h0])
  have hc0 := lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * T + 100) hc
  have hcd : C * d + 1 ≤ C := by
    have he : C * (1 - d) = 3 * T + 100 := div_mul_cancel₀ _ hd0.ne'
    linarith only [he, Nat.cast_nonneg (α := ℝ) T]
  let E := fun X : ℕ => (Icc 4 X).filter fun M => Even M ∧ ¬Good M
  refine ⟨C, hc0, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    intro hx
    change ((E X).card : ℝ) ≤ C * (X : ℝ) ^ a
    by_cases hsmall : X < 3 * T + 100
    · have hcard : (E X).card ≤ X := by
        have hsub : E X ⊆ Icc 1 X := (filter_subset _ _).trans (Icc_subset_Icc (by norm_num) le_rfl)
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
      exact (Nat.cast_le.mpr hcard).trans ((show (X : ℝ) ≤ 3 * T + 100 by
        exact_mod_cast hsmall.le).trans (hc.trans (le_mul_of_one_le_right hc0.le
          (Real.one_le_rpow (by exact_mod_cast hx) ha.le))))
    let N := X / 3
    let Y := 11 * X / 12
    have hn : T ≤ N := by unfold N; omega
    have hny : N ≤ X := by unfold N; omega
    have hy : 1 ≤ Y := by unfold Y; omega
    have hyx : Y < X := by unfold Y; omega
    obtain ⟨hgood, hcard⟩ := hT N hn
    have hsub : E X ⊆ E Y ∪ bad N := by
      intro M hm
      obtain ⟨hi, he, hng⟩ := mem_filter.mp hm
      obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hi
      by_cases hmy : M ≤ Y
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm₁, hmy⟩, he, hng⟩))
      · refine mem_union.mpr (Or.inr (Classical.byContradiction fun h => hng (hgood M he ?_ ?_ h)))
        · unfold N
          unfold Y at hmy
          omega
        · unfold N
          omega
    have hratio : (Y : ℝ) ≤ 11 / 12 * (X : ℝ) := by
      have hnat : 12 * Y ≤ 11 * X := by unfold Y; omega
      have hr : 12 * (Y : ℝ) ≤ 11 * X := by exact_mod_cast hnat
      linarith only [hr]
    calc
      _ ≤ ((E Y).card : ℝ) + ((bad N).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ C * (Y : ℝ) ^ a + (N : ℝ) ^ a := add_le_add (ih Y hyx hy) hcard
      _ ≤ C * (11 / 12 * (X : ℝ)) ^ a + (X : ℝ) ^ a :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio ha.le)
          hc0.le) (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hny) ha.le)
      _ = (C * d + 1) * (X : ℝ) ^ a := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)]
        unfold d
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcd (by positivity)

/-- One first prime for each unordered representation with two distinct primes
separated by at most the stated sublinear gap. -/
def closePrimes (M : ℕ) : Finset ℕ :=
  (range M).filter fun p => p.Prime ∧ (M - p).Prime ∧ p < M - p ∧
    ((M - p - p : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 - 1 / 25000 : ℝ)

private theorem close_count {M : ℕ} (hm : 2 ≤ M) (he : Even M) (hg : Good M)
    {k : ℕ} (h₁ : 1 ≤ k) (h₂ : 8 * k ≤ M)
    (h₃ : 2 * (k : ℝ) ≤ (M : ℝ) ^ (1 - 1 / 25000 : ℝ))
    (h₄ : (M : ℝ) ^ (1 - 1 / 25000 : ℝ) ≤ 4 * ((k - 1 : ℕ) : ℝ))
    (h₅ : (M : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤ ((k - 1 : ℕ) : ℝ)) :
    (M : ℝ) ^ (1 - 1 / 25000 : ℝ) / (16 * Real.log M ^ 2) ≤
      ((closePrimes M).card : ℝ) := by
  obtain ⟨m, h⟩ := he
  have hlength : m - 1 - (m - k) = k - 1 := by omega
  have hlo := (hg (m - k) (m - 1) (by omega) (by omega) (by omega)).2
  rw [hlength] at hlo
  have hsub : firstPrimes M (m - k) (m - 1) ⊆ closePrimes M := by
    intro p hp
    obtain ⟨hi, hpp, hqp⟩ := mem_filter.mp hp
    rw [mem_Ioc] at hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hpp, hqp, by omega, ?_⟩
    exact (show ((M - p - p : ℕ) : ℝ) ≤ 2 * k by
      exact_mod_cast (show M - p - p ≤ 2 * k by omega)).trans h₃
  have hlog := Real.log_pos (show (1 : ℝ) < M by exact_mod_cast hm)
  refine le_trans ?_ ((hlo h₅).trans (Nat.cast_le.mpr (card_le_card hsub)))
  calc
    _ ≤ 4 * ((k - 1 : ℕ) : ℝ) / (16 * Real.log M ^ 2) :=
      div_le_div_of_nonneg_right h₄ (by positivity)
    _ = _ := by
      rw [show (16 : ℝ) * Real.log M ^ 2 = 4 * (4 * Real.log M ^ 2) by ring]
      exact mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)

private theorem eventually_close_count :
    ∀ᶠ M : ℕ in atTop, Even M → Good M →
      (M : ℝ) ^ (1 - 1 / 25000 : ℝ) / (16 * Real.log M ^ 2) ≤
        ((closePrimes M).card : ℝ) := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_pow_ge 8 (show (0 : ℝ) < 1 - 1 / 25000 by norm_num),
    eventually_pow_ge 4 (show (0 : ℝ) < 1 / 25000 by norm_num),
    eventually_pow_ge 4 (show (0 : ℝ) < 1 / 20000 - 1 / 25000 by norm_num)]
    with M hm h8 h4 hd
  intro he hg
  have hx : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let D := (M : ℝ) ^ (1 - 1 / 25000 : ℝ)
  have hd8 : 8 ≤ D := h8
  have hD : 4 * D ≤ M := by
    refine (mul_le_mul_of_nonneg_right h4 (by linarith only [hd8] : 0 ≤ D)).trans ?_
    unfold D
    rw [← Real.rpow_add hx, show (1 / 25000 : ℝ) + (1 - 1 / 25000) = 1 by norm_num,
      Real.rpow_one]
  have hD' : 4 * (M : ℝ) ^ (1 - 1 / 20000 : ℝ) ≤ D := by
    refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
    rw [← Real.rpow_add hx,
      show (1 / 20000 - 1 / 25000 : ℝ) + (1 - 1 / 20000) = 1 - 1 / 25000 by norm_num]
  let k := ⌊D / 2⌋₊
  have hk : (k : ℝ) ≤ D / 2 := Nat.floor_le (by linarith only [hd8])
  have hk' : D / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith only [hk', hd8])
  have h₂ : 8 * k ≤ M := by
    exact_mod_cast (show 8 * (k : ℝ) ≤ M by linarith only [hk, hD])
  have h₄ : D ≤ 4 * ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h₁, Nat.cast_one]
    linarith only [hk', hd8]
  exact close_count hm he hg h₁ h₂ (show 2 * (k : ℝ) ≤ D by linarith only [hk]) h₄
    (by linarith only [hD', h₄])

/-- **Almost equal, distinct primes.** Outside a power-saving exceptional set,
at least `M^(1-1/25000)/(16 log² M)` different primes `p` satisfy
`p < M-p`, `M-p` prime and `M-2p ≤ M^(1-1/25000)`. -/
theorem exists_close_primes_exceptional_set :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M => Even M ∧
        ((closePrimes M).card : ℝ) < (M : ℝ) ^ (1 - 1 / 25000 : ℝ) /
          (16 * Real.log M ^ 2))).card : ℝ) ≤ C * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp eventually_close_count
  obtain ⟨C, hc, h⟩ := exists_maximal_interval_exceptional_set
  refine ⟨T + C, by positivity, ?_⟩
  intro X hx
  let E := (Icc 4 X).filter fun M => Even M ∧ ¬Good M
  have hsub : ((Icc 4 X).filter (fun M => Even M ∧
      ((closePrimes M).card : ℝ) < (M : ℝ) ^ (1 - 1 / 25000 : ℝ) /
        (16 * Real.log M ^ 2))) ⊆ range T ∪ E := by
    intro M hm
    obtain ⟨hi, he, hlt⟩ := mem_filter.mp hm
    rcases lt_or_ge M T with hmt | hmt
    · exact mem_union.mpr (Or.inl (mem_range.mpr hmt))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi, he, fun hg =>
      (not_lt_of_ge (hT M hmt he hg)) hlt⟩))
  calc
    _ ≤ (T : ℝ) + (E.card : ℝ) := by
      have hcard := (card_le_card hsub).trans (card_union_le (range T) E)
      rw [card_range] at hcard
      exact_mod_cast hcard
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg T)
        (Real.one_le_rpow (by exact_mod_cast hx) (by norm_num))) (h X hx)

/-- The exceptional-set saving persists when the two primes must be distinct
and the gap must be sublinear in the target. -/
theorem exists_almost_equal_goldbach_exceptional_set :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M => Even M ∧ ¬ ∃ p q : ℕ,
        p.Prime ∧ q.Prime ∧ p < q ∧ p + q = M ∧
          ((q - p : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 - 1 / 25000 : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (4999 / 5000 : ℝ) := by
  obtain ⟨C, hc, h⟩ := exists_close_primes_exceptional_set
  refine ⟨C, hc, fun X hx => le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h X hx)⟩
  intro M hm
  obtain ⟨hi, he, hno⟩ := mem_filter.mp hm
  have hempty : closePrimes M = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hr, hp, hq, hlt, hgap⟩ := mem_filter.mp hp
    exact hno ⟨p, M - p, hp, hq, hlt, Nat.add_sub_of_le (mem_range.mp hr).le, hgap⟩
  refine mem_filter.mpr ⟨hi, he, ?_⟩
  rw [hempty, card_empty, Nat.cast_zero]
  have h4 := (mem_Icc.mp hi).1
  have hm1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hm0 := zero_lt_one.trans hm1
  have hlog := Real.log_pos hm1
  positivity

end

end GaloisForLFunctions.Goldbach.CircleMethod.Intervals

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.Intervals.exists_maximal_interval_exceptional_set
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.Intervals.exists_close_primes_exceptional_set
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.Intervals.exists_almost_equal_goldbach_exceptional_set
