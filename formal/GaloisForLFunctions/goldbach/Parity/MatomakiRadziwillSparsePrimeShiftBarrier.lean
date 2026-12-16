import GaloisForLFunctions.MatomakiRadziwill.LiouvilleShortSums
import GaloisForLFunctions.RHTower.PrimeWindowLogPowerCount

/-!
# Unconditional Matomäki–Radziwiłł Constant-Width Short-Window Parity Balance on Dense Shifts and the Sparse Prime-Shift `{-1, +1}` Barrier

Applying the unconditional Matomäki–Radziwiłł short-window mean-square theorem for Liouville's
function (`MatomakiRadziwill.exists_short_sum_mean_square_liouville_le`) to shifted constant-width
windows `(X + k, X + k + h]` reveals a sharp density threshold between positive-density shift
families and sparse prime-complement Goldbach shifts `3 X - p` (`p ∈ windowPrimes X (2 X)`):

1. **Unconditional constant-width short-window parity balance across every positive-density shift
   family (`card_liouville_signs_ge_of_norm_short_sum_le`,
   `exists_dense_shifts_constant_window_both_liouville_signs`):**
   Whenever `‖∑_{n ∈ Ioc m (m + h)} (λ(n) : ℂ)‖ ≤ η h`, both `λ(n) = -1` (odd `Ω(n)`) and
   `λ(n) = +1` (even `Ω(n)`) occur with multiplicity at least `((1 - η) / 2) h` in `Ioc m (m + h)`.
   By Markov's inequality on `exists_short_sum_mean_square_liouville_le`, for every `δ ∈ (0, 1]` and
   `η ∈ (0, 1)`, at constant window width `h ≥ max h₀ 1`, strictly more than half of the shifts in
   every subset `S ⊆ range X` of cardinality `|S| ≥ δ X` simultaneously carry `≥ ((1 - η) / 2) h`
   integers of each Liouville sign.

2. **Exact `(log X)^(1 / 2)` sparse prime-shift Cauchy–Schwarz loss
   (`prime_shifted_short_sum_cauchy_schwarz_le`):**
   Restricting `X + k = 3 X - p` to `p ∈ windowPrimes X (2 X)` under Cauchy–Schwarz yields
   `|∑_{X < p ≤ 2 X} ∑_{3 X - p < n ≤ 3 X - p + h} λ(n)| ≤ √(2 ε) h X / √(log X)`, losing
   `√(log X)` relative to the trivial prime-support ceiling `2 h X / log X`.

3. **Exact `64 r⁴ #(windowPrimes X (2 X))` Fubini mean-square ceiling and `{-1, +1}` adversarial
   prime-shift saturation (`sum_sq_adversarialPrimeEvadingSign_le`,
   `exists_pm_one_witness_matomaki_radziwill_and_prime_saturation`):**
   Setting `s(n) = +1` on `⋃_{p ∈ windowPrimes X (2 X)} Ioc (3 X - p) (3 X - p + 2 r)` and
   `s(n) = (-1)^n` outside produces a `{-1, +1}`-valued sequence that is identically `+1` (zero
   odd-`Ω` detections) on every prime-shifted window while satisfying the full Matomäki–Radziwiłł
   all-interval mean-square budget `∑_{k < X} (∑_{X + k < n ≤ X + k + 2 r} s(n))² ≤ ε (2 r)² X` for
   every `ε > 0` and all sufficiently large `X`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset Filter Topology ArithmeticFunction GaloisForLFunctions.MatomakiRadziwill
open _root_.RHTower _root_.RHTower.PrimeCells
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact Short-Window `±1` Multiplicity and Unconditional Dense-Shift Parity Balance -/

private lemma liouville_eq_one_or_neg_one {n : ℕ} (hn : n ≠ 0) :
    liouville n = 1 ∨ liouville n = -1 := by
  rw [liouville_apply hn]
  exact neg_one_pow_eq_or ℤ (cardFactors n)

/-- **Exact `±1` Liouville multiplicity lower bound from short-window cancellation:**
if `‖∑_{n ∈ Ioc m (m + h)} (λ(n) : ℂ)‖ ≤ η h`, then both `λ(n) = -1` and `λ(n) = +1` occur at
least `((1 - η) / 2) h` times in `Ioc m (m + h)`. -/
theorem card_liouville_signs_ge_of_norm_short_sum_le {m h : ℕ} {η : ℝ}
    (hsum : ‖∑ n ∈ Ioc m (m + h), (liouville n : ℂ)‖ ≤ η * (h : ℝ)) :
    ((1 - η) / 2) * (h : ℝ) ≤
        (((Ioc m (m + h)).filter (fun n => liouville n = -1)).card : ℝ) ∧
      ((1 - η) / 2) * (h : ℝ) ≤
        (((Ioc m (m + h)).filter (fun n => liouville n = 1)).card : ℝ) := by
  set I := Ioc m (m + h)
  set I_pos := I.filter (fun n => liouville n = 1)
  set I_neg := I.filter (fun n => liouville n = -1)
  have hnot_pos_eq_neg : I.filter (fun n => ¬ liouville n = 1) = I_neg := by
    ext n
    simp only [I_neg, mem_filter]
    constructor
    · rintro ⟨hnI, hne1⟩
      have hn0 : n ≠ 0 := by have h1 := (mem_Ioc.mp hnI).1; omega
      rcases liouville_eq_one_or_neg_one hn0 with h1 | hm1
      · exact False.elim (hne1 h1)
      · exact ⟨hnI, hm1⟩
    · rintro ⟨hnI, hm1⟩
      refine ⟨hnI, ?_⟩
      rw [hm1]; norm_num
  have hcard_part : (I_pos.card : ℝ) + (I_neg.card : ℝ) = (h : ℝ) := by
    have hnat := card_filter_add_card_filter_not (s := I) (fun n => liouville n = 1)
    rw [hnot_pos_eq_neg] at hnat
    have hI_card : I.card = h := by
      simp only [I, Nat.card_Ioc]
      omega
    rw [hI_card] at hnat
    exact_mod_cast hnat
  have hsum_real_eq :
      ∑ n ∈ I, ((liouville n : ℤ) : ℝ) = (I_pos.card : ℝ) - (I_neg.card : ℝ) := by
    have hsp := (sum_filter_add_sum_filter_not I (fun n => liouville n = 1)
      (fun n => ((liouville n : ℤ) : ℝ))).symm
    rw [hnot_pos_eq_neg] at hsp
    have hp1 : ∑ n ∈ I_pos, ((liouville n : ℤ) : ℝ) = (I_pos.card : ℝ) := by
      have hc : ∀ n ∈ I_pos, ((liouville n : ℤ) : ℝ) = 1 := by
        intro n hn; rw [(mem_filter.mp hn).2]; norm_num
      rw [sum_congr rfl hc]; simp
    have hm1 : ∑ n ∈ I_neg, ((liouville n : ℤ) : ℝ) = -(I_neg.card : ℝ) := by
      have hc : ∀ n ∈ I_neg, ((liouville n : ℤ) : ℝ) = -1 := by
        intro n hn; rw [(mem_filter.mp hn).2]; norm_num
      rw [sum_congr rfl hc]; simp
    linarith
  have habs_le : |∑ n ∈ I, ((liouville n : ℤ) : ℝ)| ≤ η * (h : ℝ) := by
    have hcast :
        (∑ n ∈ I, (liouville n : ℂ)) = (((∑ n ∈ I, ((liouville n : ℤ) : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hsum
    exact hsum
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs_le
  rw [hsum_real_eq] at hlo hhi
  constructor <;> linarith

/-- **Unconditional Matomäki–Radziwiłł constant-width short-window parity balance on dense shifts:**
for every density `δ ∈ (0, 1]` and tolerance `η ∈ (0, 1)`, there exists `h₀ : ℕ` such that for every
`h ≥ max h₀ 1`, there exists `X₀ : ℕ` such that for every `X ≥ max X₀ 1` and every `S ⊆ range X`
with `δ X ≤ |S|`, strictly more than `|S| / 2` shifts `k ∈ S` carry at least `((1 - η) / 2) h`
integers of each Liouville sign `λ(n) = -1` and `λ(n) = +1` in `Ioc (X + k) (X + k + h)`. -/
theorem exists_dense_shifts_constant_window_both_liouville_signs
    {δ η : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (hη0 : 0 < η) (_hη1 : η < 1) :
    ∃ h₀ : ℕ, ∀ h : ℕ, max h₀ 1 ≤ h → ∃ X₀ : ℕ, ∀ X : ℕ, max X₀ 1 ≤ X →
      ∀ S : Finset ℕ, S ⊆ range X → δ * (X : ℝ) ≤ (S.card : ℝ) →
        (1 / 2) * (S.card : ℝ) <
          ((S.filter (fun k =>
            ((1 - η) / 2) * (h : ℝ) ≤
              (((Ioc (X + k) (X + k + h)).filter (fun n => liouville n = -1)).card : ℝ) ∧
            ((1 - η) / 2) * (h : ℝ) ≤
              (((Ioc (X + k) (X + k + h)).filter (fun n => liouville n = 1)).card : ℝ))).card : ℝ) := by
  have hε : 0 < δ * η ^ 2 / 4 := by positivity
  obtain ⟨h₀, hh₀⟩ := exists_short_sum_mean_square_liouville_le hε
  refine ⟨h₀, fun h hh => ?_⟩
  have hh_ge : h₀ ≤ h := (le_max_left h₀ 1).trans hh
  have hh1 : 1 ≤ h := (le_max_right h₀ 1).trans hh
  have hhr_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  obtain ⟨X₀, hX₀⟩ := hh₀ h hh_ge
  refine ⟨X₀, fun X hX S hS_sub hS_dense => ?_⟩
  have hX_ge : X₀ ≤ X := (le_max_left X₀ 1).trans hX
  have hX1 : 1 ≤ X := (le_max_right X₀ 1).trans hX
  have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hS_pos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_dense
  have hmr := hX₀ X hX_ge
  set Pgood : ℕ → Prop := fun k =>
    ‖∑ n ∈ Ioc (X + k) (X + k + h), (liouville n : ℂ)‖ ≤ η * (h : ℝ)
  set Bgood : ℕ → Prop := fun k =>
    ((1 - η) / 2) * (h : ℝ) ≤
      (((Ioc (X + k) (X + k + h)).filter (fun n => liouville n = -1)).card : ℝ) ∧
    ((1 - η) / 2) * (h : ℝ) ≤
      (((Ioc (X + k) (X + k + h)).filter (fun n => liouville n = 1)).card : ℝ)
  have hsub_good : S.filter Pgood ⊆ S.filter Bgood := by
    intro k hk
    obtain ⟨hkS, hkP⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hkS, card_liouville_signs_ge_of_norm_short_sum_le hkP⟩
  have hbad_markov :
      (((S.filter (fun k => ¬ Pgood k)).card : ℝ)) * (η * (h : ℝ)) ^ 2 ≤
        (δ * η ^ 2 / 4) * (h : ℝ) ^ 2 * (X : ℝ) := by
    have hbad_sub : S.filter (fun k => ¬ Pgood k) ⊆ range X :=
      (filter_subset _ S).trans hS_sub
    calc
      (((S.filter (fun k => ¬ Pgood k)).card : ℝ)) * (η * (h : ℝ)) ^ 2
          = ∑ _k ∈ S.filter (fun k => ¬ Pgood k), (η * (h : ℝ)) ^ 2 := by simp
      _ ≤ ∑ k ∈ S.filter (fun k => ¬ Pgood k),
            ‖∑ n ∈ Ioc (X + k) (X + k + h), (liouville n : ℂ)‖ ^ 2 := by
          refine sum_le_sum fun k hk => ?_
          have hgt : η * (h : ℝ) < ‖∑ n ∈ Ioc (X + k) (X + k + h), (liouville n : ℂ)‖ :=
            not_le.mp (mem_filter.mp hk).2
          have hnn : 0 ≤ η * (h : ℝ) := by positivity
          exact sq_le_sq' (by linarith) hgt.le
      _ ≤ ∑ k ∈ range X,
            ‖∑ n ∈ Ioc (X + k) (X + k + h), (liouville n : ℂ)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ => sq_nonneg _
      _ ≤ (δ * η ^ 2 / 4) * (h : ℝ) ^ 2 * (X : ℝ) := hmr
  have hbad_quarter : (((S.filter (fun k => ¬ Pgood k)).card : ℝ)) ≤ (1 / 4) * (S.card : ℝ) := by
    have h1 :
        (((S.filter (fun k => ¬ Pgood k)).card : ℝ)) * (η ^ 2 * (h : ℝ) ^ 2) ≤
          ((1 / 4) * (S.card : ℝ)) * (η ^ 2 * (h : ℝ) ^ 2) := by
      have heq1 : (η * (h : ℝ)) ^ 2 = η ^ 2 * (h : ℝ) ^ 2 := by ring
      have h2 : (δ * η ^ 2 / 4) * (h : ℝ) ^ 2 * (X : ℝ) ≤
          ((1 / 4) * (S.card : ℝ)) * (η ^ 2 * (h : ℝ) ^ 2) := by
        have hpos_eh : 0 ≤ (η ^ 2 / 4) * (h : ℝ) ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left hS_dense hpos_eh
        linarith
      rw [heq1] at hbad_markov
      exact hbad_markov.trans h2
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hpart :
      ((S.filter Pgood).card : ℝ) + (((S.filter (fun k => ¬ Pgood k)).card : ℝ)) = (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) Pgood
  have hgood_le : ((S.filter Pgood).card : ℝ) ≤ ((S.filter Bgood).card : ℝ) := by
    exact_mod_cast card_le_card hsub_good
  linarith

/-! ## §2. Prime-Shifted Constant-Window Cauchy–Schwarz `(log X)^(1 / 2)` Loss -/

private lemma sq_sum_le_card_mul_sum_sq_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
        2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hpt : ∀ i ∈ s,
        (∑ j ∈ s, (f i - f j) ^ 2) =
          (s.card : ℝ) * f i ^ 2 + (∑ j ∈ s, f j ^ 2) - 2 * f i * (∑ j ∈ s, f j) := by
      intro i _
      have hv : ∀ j ∈ s, (f i - f j) ^ 2 = (f i ^ 2 + f j ^ 2) - (2 * f i) * f j :=
        fun _ _ => by ring
      rw [sum_congr rfl hv, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hpull : (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have h1 : ∀ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = (2 * ∑ j ∈ s, f j) * f i :=
        fun _ _ => by ring
      rw [sum_congr rfl h1, ← mul_sum, sq]
      ring
    rw [hpull]
    ring
  linarith

/-- **Prime-shifted constant-window Liouville Cauchy–Schwarz bound:**
restricting `X + k = 3 X - p` to `p ∈ windowPrimes X (2 X)` under Cauchy–Schwarz yields
`|∑_{p ∈ windowPrimes X (2 X)} ∑_{3 X - p < n ≤ 3 X - p + h} λ(n)| ≤ √(2 ε) h X / √(log X)`. -/
theorem prime_shifted_short_sum_cauchy_schwarz_le {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      |∑ p ∈ windowPrimes (X : ℝ) (2 * (X : ℝ)),
          ∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ)| ≤
        Real.sqrt (2 * ε) * (h : ℝ) * ((X : ℝ) / Real.sqrt (Real.log (X : ℝ))) := by
  obtain ⟨h₀, hh₀⟩ := exists_short_sum_mean_square_liouville_le hε
  obtain ⟨R₁, _, hup⟩ := exists_card_windowPrimes_le 1 (ε := 1) (by norm_num)
  refine ⟨h₀, fun h hh => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hh₀ h hh
  have hev : ∀ᶠ X : ℝ in atTop, R₁ ≤ X ∧ (X₁ : ℝ) ≤ X ∧ 3 ≤ X ∧ 1 ≤ Real.log X :=
    (eventually_ge_atTop R₁).and ((eventually_ge_atTop (X₁ : ℝ)).and
      ((eventually_ge_atTop 3).and (Real.tendsto_log_atTop.eventually_ge_atTop 1)))
  obtain ⟨X_real, hX_real⟩ := eventually_atTop.mp hev
  refine ⟨max ⌈X_real⌉₊ 3, le_max_right _ _, fun X hX => ?_⟩
  have hX_ge_real : X_real ≤ (X : ℝ) :=
    (Nat.le_ceil X_real).trans (by exact_mod_cast (le_max_left _ _).trans hX)
  obtain ⟨hXR₁, hXX₁, hX3, hL1⟩ := hX_real (X : ℝ) hX_ge_real
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hL0 : 0 < Real.log (X : ℝ) := by linarith
  have hmr := hX₁ X (by exact_mod_cast hXX₁)
  set P := windowPrimes (X : ℝ) (2 * (X : ℝ))
  have hP_card : (P.card : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ) := by
    have hgap : (X : ℝ) / Real.log (X : ℝ) ^ (1 : ℝ) ≤ 2 * (X : ℝ) - (X : ℝ) := by
      rw [Real.rpow_one, show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring]
      exact div_le_self hX0.le hL1
    have h1 := hup (X : ℝ) hXR₁ (X : ℝ) (2 * (X : ℝ)) le_rfl (by linarith) le_rfl hgap
    calc
      (P.card : ℝ) ≤ (1 + 1) * (2 * (X : ℝ) - (X : ℝ)) / Real.log (X : ℝ) := h1
      _ = 2 * (X : ℝ) / Real.log (X : ℝ) := by ring
  have hcs := sq_sum_le_card_mul_sum_sq_finset P
    (fun p => ∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ))
  -- Embed `P` injectively into `range X` via `p ↦ 2 * X - p`.
  have hinj : Set.InjOn (fun p => 2 * X - p) ↑P := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, _, h1_hi⟩ := (mem_windowPrimes hX0.le (by linarith)).mp hp₁
    obtain ⟨_, _, h2_hi⟩ := (mem_windowPrimes hX0.le (by linarith)).mp hp₂
    have h1 : p₁ ≤ 2 * X := by exact_mod_cast h1_hi
    have h2 : p₂ ≤ 2 * X := by exact_mod_cast h2_hi
    dsimp only at heq
    omega
  have himg_sub : P.image (fun p => 2 * X - p) ⊆ range X := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    obtain ⟨_, hp_lo, hp_hi⟩ := (mem_windowPrimes hX0.le (by linarith)).mp hp
    have h1 : X < p := by exact_mod_cast hp_lo
    have h2 : p ≤ 2 * X := by exact_mod_cast hp_hi
    rw [mem_range]
    omega
  have hsum_sq_le :
      ∑ p ∈ P, (∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ)) ^ 2 ≤
        ε * (h : ℝ) ^ 2 * (X : ℝ) := by
    have hrew :
        ∑ p ∈ P, (∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ)) ^ 2 =
          ∑ k ∈ P.image (fun p => 2 * X - p),
            ‖∑ n ∈ Ioc (X + k) (X + k + h), (liouville n : ℂ)‖ ^ 2 := by
      rw [sum_image hinj]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨_, _, hp_hi⟩ := (mem_windowPrimes hX0.le (by linarith)).mp hp
      have hp_le : p ≤ 2 * X := by exact_mod_cast hp_hi
      have hshift : X + (2 * X - p) = 3 * X - p := by omega
      rw [hshift]
      have hcast :
          (∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), (liouville n : ℂ)) =
            (((∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hrew]
    exact (sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => sq_nonneg _).trans hmr
  have hsq_bound :
      (∑ p ∈ P, ∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ)) ^ 2 ≤
        (Real.sqrt (2 * ε) * (h : ℝ) * ((X : ℝ) / Real.sqrt (Real.log (X : ℝ)))) ^ 2 := by
    calc
      (∑ p ∈ P, ∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ)) ^ 2
          ≤ (P.card : ℝ) *
              ∑ p ∈ P, (∑ n ∈ Ioc (3 * X - p) (3 * X - p + h), ((liouville n : ℤ) : ℝ)) ^ 2 := hcs
      _ ≤ (2 * (X : ℝ) / Real.log (X : ℝ)) * (ε * (h : ℝ) ^ 2 * (X : ℝ)) :=
          mul_le_mul hP_card hsum_sq_le
            (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (Real.sqrt (2 * ε) * (h : ℝ) * ((X : ℝ) / Real.sqrt (Real.log (X : ℝ)))) ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hL0.le]
          ring
  have hrhs_nn : 0 ≤ Real.sqrt (2 * ε) * (h : ℝ) * ((X : ℝ) / Real.sqrt (Real.log (X : ℝ))) := by
    positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq_bound

/-! ## §3. Exact Fubini Mean-Square Ceiling and `{-1, +1}` Adversarial Prime-Shift Saturation -/

/-- Union of even-width prime-shifted short windows `⋃_{p ∈ windowPrimes X (2 X)} Ioc (3 X - p) (3 X - p + 2 r)`. -/
def primeShiftedEvenUnion (X r : ℕ) : Finset ℕ :=
  (windowPrimes (X : ℝ) (2 * (X : ℝ))).biUnion fun p => Ioc (3 * X - p) (3 * X - p + 2 * r)

/-- Adversarial `{-1, +1}`-valued sequence equal to `+1` on `primeShiftedEvenUnion X r` and `(-1)^n` outside. -/
def adversarialPrimeEvadingSign (X r n : ℕ) : ℤ :=
  if n ∈ primeShiftedEvenUnion X r then 1 else (-1 : ℤ) ^ n

private lemma sum_Ioc_even_neg_one_pow (m r : ℕ) :
    ∑ n ∈ Ioc m (m + 2 * r), (-1 : ℝ) ^ n = 0 := by
  induction r with
  | zero => simp
  | succ k ih =>
      have h1 : m + 2 * (k + 1) = (m + 2 * k + 1) + 1 := by omega
      have h2 : m + 2 * k + 1 = (m + 2 * k) + 1 := by omega
      rw [h1, sum_Ioc_succ_top (by omega), h2, sum_Ioc_succ_top (by omega), ih, zero_add]
      rw [pow_succ (-1 : ℝ) (m + 2 * k + 1)]
      ring

/-- **Exact `64 r⁴ #(windowPrimes X (2 X))` Fubini mean-square ceiling:**
for every `X, r : ℕ`, the all-interval short-window mean square of `adversarialPrimeEvadingSign X r`
at width `2 r` is bounded by `64 r⁴ #(windowPrimes X (2 X))`. -/
theorem sum_sq_adversarialPrimeEvadingSign_le (X r : ℕ) :
    ∑ k ∈ range X,
        (∑ n ∈ Ioc (X + k) (X + k + 2 * r),
          ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)) ^ 2 ≤
      64 * (r : ℝ) ^ 4 * ((windowPrimes (X : ℝ) (2 * (X : ℝ))).card : ℝ) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hrr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    set U := primeShiftedEvenUnion X r
    have hU_card : (U.card : ℝ) ≤ 2 * (r : ℝ) * ((windowPrimes (X : ℝ) (2 * (X : ℝ))).card : ℝ) := by
      have hnat : U.card ≤ (2 * r) * (windowPrimes (X : ℝ) (2 * (X : ℝ))).card := by
        unfold U primeShiftedEvenUnion
        calc
          ((windowPrimes (X : ℝ) (2 * (X : ℝ))).biUnion
              fun p => Ioc (3 * X - p) (3 * X - p + 2 * r)).card
              ≤ ∑ p ∈ windowPrimes (X : ℝ) (2 * (X : ℝ)),
                  (Ioc (3 * X - p) (3 * X - p + 2 * r)).card := card_biUnion_le
          _ = ∑ _p ∈ windowPrimes (X : ℝ) (2 * (X : ℝ)), (2 * r) := by
                refine sum_congr rfl fun _ _ => ?_
                rw [Nat.card_Ioc]; omega
          _ = (2 * r) * (windowPrimes (X : ℝ) (2 * (X : ℝ))).card := by
                rw [sum_const, smul_eq_mul, mul_comm]
      have hreal : (U.card : ℝ) ≤ ((2 * r : ℕ) : ℝ) * ((windowPrimes (X : ℝ) (2 * (X : ℝ))).card : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
    have hterm_sq : ∀ k ∈ range X,
        (∑ n ∈ Ioc (X + k) (X + k + 2 * r),
          ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)) ^ 2 ≤
          16 * (r : ℝ) ^ 2 * ∑ u ∈ U, (if u ∈ Ioc (X + k) (X + k + 2 * r) then (1 : ℝ) else 0) := by
      intro k _
      set Ik := Ioc (X + k) (X + k + 2 * r)
      have hdiff :
          ∑ n ∈ Ik, ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ) =
            ∑ n ∈ Ik ∩ U, (1 - (-1 : ℝ) ^ n) := by
        have hz := sum_Ioc_even_neg_one_pow (X + k) r
        calc
          ∑ n ∈ Ik, ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)
              = ∑ n ∈ Ik, ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ) -
                  ∑ n ∈ Ik, (-1 : ℝ) ^ n := by rw [hz, sub_zero]
          _ = ∑ n ∈ Ik, (((adversarialPrimeEvadingSign X r n : ℤ) : ℝ) - (-1 : ℝ) ^ n) := by
                rw [← sum_sub_distrib]
          _ = ∑ n ∈ Ik.filter (· ∈ U), (1 - (-1 : ℝ) ^ n) := by
                rw [sum_filter]
                refine sum_congr rfl fun n _ => ?_
                unfold adversarialPrimeEvadingSign
                by_cases hnU : n ∈ U
                · rw [if_pos hnU, if_pos hnU]; push_cast; rfl
                · rw [if_neg hnU, if_neg hnU]; push_cast; ring
          _ = ∑ n ∈ Ik ∩ U, (1 - (-1 : ℝ) ^ n) := by
                rw [filter_mem_eq_inter]
      have habs_le :
          |∑ n ∈ Ik, ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)| ≤
            2 * ((Ik ∩ U).card : ℝ) := by
        rw [hdiff]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ n ∈ Ik ∩ U, |1 - (-1 : ℝ) ^ n|
              ≤ ∑ _n ∈ Ik ∩ U, (2 : ℝ) := by
                refine sum_le_sum fun n _ => ?_
                rcases neg_one_pow_eq_or ℝ n with h1 | hm1
                · rw [h1]; norm_num
                · rw [hm1]; norm_num
          _ = 2 * ((Ik ∩ U).card : ℝ) := by simp [mul_comm]
      have hcard_Ik : ((Ik ∩ U).card : ℝ) ≤ 2 * (r : ℝ) := by
        have hnat : (Ik ∩ U).card ≤ 2 * r := by
          calc
            (Ik ∩ U).card ≤ Ik.card := card_le_card inter_subset_left
            _ = 2 * r := by simp only [Ik, Nat.card_Ioc]; omega
        have hr_cast : ((Ik ∩ U).card : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr_cast
        exact hr_cast
      have hcard_ind :
          ((Ik ∩ U).card : ℝ) = ∑ u ∈ U, (if u ∈ Ik then (1 : ℝ) else 0) := by
        have h1 : Ik ∩ U = U.filter (· ∈ Ik) := by
          ext u; simp [mem_inter, mem_filter, and_comm]
        rw [h1, card_filter]
        push_cast; rfl
      calc
        (∑ n ∈ Ik, ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)) ^ 2
            = |∑ n ∈ Ik, ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * ((Ik ∩ U).card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ = 4 * ((Ik ∩ U).card : ℝ) * ((Ik ∩ U).card : ℝ) := by ring
        _ ≤ 4 * (2 * (r : ℝ)) * ((Ik ∩ U).card : ℝ) := by gcongr
        _ ≤ 16 * (r : ℝ) ^ 2 * ((Ik ∩ U).card : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
        _ = 16 * (r : ℝ) ^ 2 * ∑ u ∈ U, (if u ∈ Ik then (1 : ℝ) else 0) := by rw [hcard_ind]
    have hhit_le : ∀ u ∈ U,
        ∑ k ∈ range X, (if u ∈ Ioc (X + k) (X + k + 2 * r) then (1 : ℝ) else 0) ≤ 2 * (r : ℝ) := by
      intro u _
      have hsub :
          (range X).filter (fun k => u ∈ Ioc (X + k) (X + k + 2 * r)) ⊆
            Ico (u - X - 2 * r) (u - X) := by
        intro k hk
        obtain ⟨_, hu_ioc⟩ := mem_filter.mp hk
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hu_ioc
        rw [mem_Ico]
        omega
      have hnat :
          ((range X).filter (fun k => u ∈ Ioc (X + k) (X + k + 2 * r))).card ≤ 2 * r := by
        calc
          ((range X).filter (fun k => u ∈ Ioc (X + k) (X + k + 2 * r))).card
              ≤ (Ico (u - X - 2 * r) (u - X)).card := card_le_card hsub
          _ = (u - X) - (u - X - 2 * r) := Nat.card_Ico _ _
          _ ≤ 2 * r := by omega
      have hsum_eq :
          ∑ k ∈ range X, (if u ∈ Ioc (X + k) (X + k + 2 * r) then (1 : ℝ) else 0) =
            (((range X).filter (fun k => u ∈ Ioc (X + k) (X + k + 2 * r))).card : ℝ) := by
        rw [← sum_filter]; simp
      rw [hsum_eq]
      have hreal :
          (((range X).filter (fun k => u ∈ Ioc (X + k) (X + k + 2 * r))).card : ℝ) ≤
            ((2 * r : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      exact hreal
    calc
      ∑ k ∈ range X,
          (∑ n ∈ Ioc (X + k) (X + k + 2 * r),
            ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)) ^ 2
          ≤ ∑ k ∈ range X,
              16 * (r : ℝ) ^ 2 *
                ∑ u ∈ U, (if u ∈ Ioc (X + k) (X + k + 2 * r) then (1 : ℝ) else 0) :=
            sum_le_sum hterm_sq
      _ = 16 * (r : ℝ) ^ 2 *
            ∑ u ∈ U, ∑ k ∈ range X, (if u ∈ Ioc (X + k) (X + k + 2 * r) then (1 : ℝ) else 0) := by
            rw [← mul_sum, sum_comm]
      _ ≤ 16 * (r : ℝ) ^ 2 * ∑ _u ∈ U, (2 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hhit_le) (by positivity)
      _ = 32 * (r : ℝ) ^ 3 * (U.card : ℝ) := by simp; ring
      _ ≤ 32 * (r : ℝ) ^ 3 * (2 * (r : ℝ) * ((windowPrimes (X : ℝ) (2 * (X : ℝ))).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hU_card (by positivity)
      _ = 64 * (r : ℝ) ^ 4 * ((windowPrimes (X : ℝ) (2 * (X : ℝ))).card : ℝ) := by ring

/-- **Adversarial `{-1, +1}` prime-shift saturation under the Matomäki–Radziwiłł budget:**
for every `r ≥ 1` and every `ε > 0`, for all sufficiently large `X`, `adversarialPrimeEvadingSign X r`
takes values in `{1, -1}`, equals `+1` identically across every prime-shifted short window
`Ioc (3 X - p) (3 X - p + 2 r)` (`p ∈ windowPrimes X (2 X)`), and satisfies
`∑_{k < X} (∑_{X + k < n ≤ X + k + 2 r} s(n))² ≤ ε (2 r)² X`. -/
theorem exists_pm_one_witness_matomaki_radziwill_and_prime_saturation
    {r : ℕ} (_hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∀ n : ℕ, adversarialPrimeEvadingSign X r n = 1 ∨
        adversarialPrimeEvadingSign X r n = -1) ∧
      (∀ p ∈ windowPrimes (X : ℝ) (2 * (X : ℝ)),
        ∀ n ∈ Ioc (3 * X - p) (3 * X - p + 2 * r),
          adversarialPrimeEvadingSign X r n = 1) ∧
      ∑ k ∈ range X,
          (∑ n ∈ Ioc (X + k) (X + k + 2 * r),
            ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)) ^ 2 ≤
        ε * ((2 * r : ℕ) : ℝ) ^ 2 * (X : ℝ) := by
  obtain ⟨R₁, _, hup⟩ := exists_card_windowPrimes_le 1 (ε := 1) (by norm_num)
  have hev : ∀ᶠ X : ℝ in atTop,
      R₁ ≤ X ∧ 3 ≤ X ∧ 1 ≤ Real.log X ∧ 32 * (r : ℝ) ^ 2 / ε ≤ Real.log X :=
    (eventually_ge_atTop R₁).and ((eventually_ge_atTop 3).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
        (Real.tendsto_log_atTop.eventually_ge_atTop _)))
  obtain ⟨X_real, hX_real⟩ := eventually_atTop.mp hev
  refine ⟨⌈X_real⌉₊, fun X hX => ?_⟩
  obtain ⟨hXR₁, hX3, hL1, hLε⟩ :=
    hX_real (X : ℝ) ((Nat.le_ceil X_real).trans (by exact_mod_cast hX))
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hL0 : 0 < Real.log (X : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold adversarialPrimeEvadingSign
    split_ifs
    · exact Or.inl rfl
    · exact neg_one_pow_eq_or ℤ n
  · intro p hp n hn
    unfold adversarialPrimeEvadingSign
    have hmem : n ∈ primeShiftedEvenUnion X r := by
      unfold primeShiftedEvenUnion
      exact mem_biUnion.mpr ⟨p, hp, hn⟩
    exact if_pos hmem
  · have hgap : (X : ℝ) / Real.log (X : ℝ) ^ (1 : ℝ) ≤ 2 * (X : ℝ) - (X : ℝ) := by
      rw [Real.rpow_one, show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring]
      exact div_le_self hX0.le hL1
    have hP_card :
        ((windowPrimes (X : ℝ) (2 * (X : ℝ))).card : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ) := by
      have h1 := hup (X : ℝ) hXR₁ (X : ℝ) (2 * (X : ℝ)) le_rfl (by linarith) le_rfl hgap
      calc
        ((windowPrimes (X : ℝ) (2 * (X : ℝ))).card : ℝ)
            ≤ (1 + 1) * (2 * (X : ℝ) - (X : ℝ)) / Real.log (X : ℝ) := h1
        _ = 2 * (X : ℝ) / Real.log (X : ℝ) := by ring
    have hfub := sum_sq_adversarialPrimeEvadingSign_le X r
    have hdiv_le : 32 * (r : ℝ) ^ 2 / Real.log (X : ℝ) ≤ ε := by
      rw [div_le_iff₀ hL0]
      rw [div_le_iff₀ hε] at hLε
      linarith
    calc
      ∑ k ∈ range X,
          (∑ n ∈ Ioc (X + k) (X + k + 2 * r),
            ((adversarialPrimeEvadingSign X r n : ℤ) : ℝ)) ^ 2
          ≤ 64 * (r : ℝ) ^ 4 * (2 * (X : ℝ) / Real.log (X : ℝ)) :=
            hfub.trans (mul_le_mul_of_nonneg_left hP_card (by positivity))
      _ = (32 * (r : ℝ) ^ 2 / Real.log (X : ℝ)) * (4 * (r : ℝ) ^ 2 * (X : ℝ)) := by ring
      _ ≤ ε * (4 * (r : ℝ) ^ 2 * (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = ε * ((2 * r : ℕ) : ℝ) ^ 2 * (X : ℝ) := by push_cast; ring

#print axioms card_liouville_signs_ge_of_norm_short_sum_le
#print axioms exists_dense_shifts_constant_window_both_liouville_signs
#print axioms prime_shifted_short_sum_cauchy_schwarz_le
#print axioms sum_sq_adversarialPrimeEvadingSign_le
#print axioms exists_pm_one_witness_matomaki_radziwill_and_prime_saturation

end
end GaloisForLFunctions.Goldbach.Parity
