import GaloisForLFunctions.RHTower.Sieve.DivisorBound
import GaloisForLFunctions.RHTower.Sieve.DivisorSquareMoment
import GaloisForLFunctions.RHTower.Sieve.HarmonicLogBound

/-!
# Multi-Fibre GCD-Weighted Weil–Kloosterman Discrepancy Ledger and Sharp `X^{11/6}` Bracket Balance

This module establishes the multi-fibre GCD-weighted Weil–Kloosterman discrepancy summation and
the sharp `X^{11/6}` rectangular area-bracketing balance for the flat prime-dilation dispersion
method:

1. **Quadratic failure of pointwise GCD majorization and `B`-independent fibre bounds**
   (`pointwise_gcd_majorant_quadratic`, `lcm_shift_gcd_kloosterman_quadratic`):
   - replacing `gcd(B, t)^{1/3}` by `t^{1/3}` turns `∑_{Y < t ≤ 2 Y} t^{2/3} gcd(B, t)^{1/3}`
     into `Y (3 Y + 1) / 2 ≥ (3 / 2) Y^2`, forfeiting the `Y^{1/3}` Weil saving;
   - at `B_Y = lcm(1, …, 2 Y)`, `gcd(B_Y, t) = t` on `(Y, 2 Y]`, so the actual sum equals
     `Y (3 Y + 1) / 2 ≥ (3 / 2) Y^2`, proving the necessity of the divisor factor `σ_{-2/3}(B) ≤ τ(B)`.

2. **Floor-error-free divisor-stratified GCD moments**
   (`sum_rpow_two_thirds_mul_gcd_one_third_le`, `sum_gcd_div_le_card_divisors_mul_invSum`):
   for every `B ≥ 1` and `Z : ℕ`,
   `∑_{1 ≤ t ≤ Z} t^{2/3} gcd(B, t)^{1/3} ≤ σ_{-2/3}(B) Z^{5/3} ≤ τ(B) Z^{5/3}` and
   `∑_{1 ≤ t ≤ Z} gcd(B, t) / t ≤ τ(B) H_Z`.

3. **Multi-fibre nonunit divisor aggregation**
   (`sum_divisors_rpow_neg_five_thirds_le`, `sum_multifibre_kloosterman_main_le`,
   `sum_multifibre_zero_freq_le`):
   via the polynomial identity
   `3 b^3 (b^2 - a^2) - 2 a^2 (b^3 - a^3) = (b - a)^2 (3 b^3 + 6 a b^2 + 4 a^2 b + 2 a^3) ≥ 0`
   at `a = (g - 1)^{1/3}`, `b = g^{1/3}`, `∑_{g ∣ D} g^{-5/3} ≤ 5 / 2`, yielding
   `∑_{g ∣ D} ∑_{1 ≤ t ≤ ⌊2 X / g⌋} t^{2/3} gcd(D / g, t)^{1/3} ≤ 10 τ(D) X^{5/3}` and
   `∑_{g ∣ D} ∑_{1 ≤ t ≤ ⌊2 X / g⌋} gcd(D / g, t) / t ≤ τ(D)^2 H_{2 X}`.

4. **Sharp `X^{11/6}` rectangular bracketing barrier and `K = max(1, ⌊X^{1/6}⌋₊)` attainment**
   (`two_mul_rpow_eleven_sixths_le_kloosterman_plus_bracket`,
   `kloosterman_plus_bracket_at_sixth_root_le`):
   `2 X^{11/6} ≤ K X^{5/3} + X^2 / K` for all `X ≥ 1` and `K > 0`, while `K(X) = max(1, ⌊X^{1/6}⌋₊)`
   attains `K(X) X^{5/3} + X^2 / K(X) + K(X) X ≤ 4 X^{11/6}` for all `X ≥ 1`.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-- Negative `2 / 3` divisor moment `σ_{-2/3}(B) = ∑_{d ∣ B} d^{-2/3}`. -/
def sigmaNegTwoThirds (B : ℕ) : ℝ :=
  ∑ d ∈ B.divisors, (d : ℝ) ^ (-(2 / 3 : ℝ))

theorem sigmaNegTwoThirds_nonneg (B : ℕ) : 0 ≤ sigmaNegTwoThirds B :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem sigmaNegTwoThirds_le_card_divisors (B : ℕ) :
    sigmaNegTwoThirds B ≤ (B.divisors.card : ℝ) := by
  unfold sigmaNegTwoThirds
  calc
    ∑ d ∈ B.divisors, (d : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ ∑ _d ∈ B.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        calc
          (d : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (d : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_pos) (by norm_num)
          _ = 1 := Real.rpow_zero _
    _ = (B.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## §1. Quadratic Obstructions to Pointwise GCD Majorization and `B`-Uniform Fibre Bounds -/

private lemma sum_Icc_cast_id (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, (t : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_Ioc_dyadic_cast_id {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ t ∈ Finset.Ioc Y (2 * Y), (t : ℝ) = (Y : ℝ) * (3 * (Y : ℝ) + 1) / 2 := by
  have hsplit :
      (∑ t ∈ Finset.Icc 1 Y, (t : ℝ)) + (∑ t ∈ Finset.Ioc Y (2 * Y), (t : ℝ)) =
        ∑ t ∈ Finset.Icc 1 (2 * Y), (t : ℝ) := by
    rw [← Finset.sum_union]
    · congr 1
      ext t
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_Icc.mp ht1).2
      have h2 := (Finset.mem_Ioc.mp ht2).1
      omega
  have h1 := sum_Icc_cast_id Y
  have h2 := sum_Icc_cast_id (2 * Y)
  push_cast at h2
  linarith

/-- **Pointwise GCD Majorization Quadratic Collapse:**
replacing `gcd(B, t)^{1/3}` by `t^{1/3}` on `(Y, 2 Y]` gives `Y (3 Y + 1) / 2 ≥ (3 / 2) Y^2`. -/
theorem pointwise_gcd_majorant_quadratic {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ t ∈ Finset.Ioc Y (2 * Y), (t : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) =
      (Y : ℝ) * (3 * (Y : ℝ) + 1) / 2 ∧
    (3 / 2 : ℝ) * (Y : ℝ) ^ 2 ≤
      ∑ t ∈ Finset.Ioc Y (2 * Y), (t : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) := by
  have heq :
      ∑ t ∈ Finset.Ioc Y (2 * Y), (t : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) =
        ∑ t ∈ Finset.Ioc Y (2 * Y), (t : ℝ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have hYt := (Finset.mem_Ioc.mp ht).1
      exact_mod_cast (show 0 < t by omega)
    rw [← Real.rpow_add ht_pos, show (2 / 3 : ℝ) + (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [heq, sum_Ioc_dyadic_cast_id hY]
  refine ⟨rfl, ?_⟩
  have hY0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  nlinarith

/-- **LCM-Shift Saturation of the GCD-Weighted Kloosterman Sum:**
for every `Y ≥ 1`, `B_Y = lcm(1, …, 2 Y) ≥ 1` forces `gcd(B_Y, t) = t` on `(Y, 2 Y]`, so the
actual sum `∑_{Y < t ≤ 2 Y} t^{2/3} gcd(B_Y, t)^{1/3}` equals `Y (3 Y + 1) / 2 ≥ (3 / 2) Y^2`,
proving that no `B`-independent `o(Y^2)` bound exists without a divisor factor. -/
theorem lcm_shift_gcd_kloosterman_quadratic {Y : ℕ} (hY : 1 ≤ Y) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∑ t ∈ Finset.Ioc Y (2 * Y),
          (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) =
        (Y : ℝ) * (3 * (Y : ℝ) + 1) / 2 ∧
      (3 / 2 : ℝ) * (Y : ℝ) ^ 2 ≤
        ∑ t ∈ Finset.Ioc Y (2 * Y),
          (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
  let B : ℕ := (Finset.Icc 1 (2 * Y)).lcm id
  have hB_ne : B ≠ 0 := by
    intro h0
    have hnot : 0 ∉ Finset.Icc 1 (2 * Y) := by simp
    have hmem : ∃ x ∈ Finset.Icc 1 (2 * Y), id x = 0 := by
      rwa [Finset.lcm_eq_zero_iff] at h0
    rcases hmem with ⟨x, hx, hx0⟩
    exact hnot (hx0 ▸ hx)
  refine ⟨B, Nat.pos_of_ne_zero hB_ne, ?_⟩
  have hcongr :
      ∑ t ∈ Finset.Ioc Y (2 * Y),
          (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) =
        ∑ t ∈ Finset.Ioc Y (2 * Y), (t : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases Finset.mem_Ioc.mp ht with ⟨ht1, ht2⟩
    have htIcc : t ∈ Finset.Icc 1 (2 * Y) := Finset.mem_Icc.mpr ⟨by omega, ht2⟩
    have hdvd : t ∣ B := Finset.dvd_lcm htIcc
    rw [Nat.gcd_eq_right hdvd]
  rw [hcongr]
  exact pointwise_gcd_majorant_quadratic hY

/-! ## §2. Floor-Error-Free Divisor-Stratified GCD Moments -/

/-- Exact count of multiples of `d ≥ 1` in `Icc 1 Z`: `# {1 ≤ t ≤ Z : d ∣ t} = Z / d`. -/
private lemma card_Icc_filter_dvd_eq_div {d : ℕ} (_hd : 1 ≤ d) (Z : ℕ) :
    ((Finset.Icc 1 Z).filter (fun t => d ∣ t)).card = Z / d := by
  have hset : (Finset.Icc 1 Z).filter (fun t => d ∣ t) = (Finset.Ioc 0 Z).filter (d ∣ ·) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
  rw [hset, Nat.Ioc_filter_dvd_card_eq_div]

/-- **Floor-Error-Free Weil–Kloosterman GCD Moment:**
for every `B ≥ 1` and `Z : ℕ`,
`∑_{1 ≤ t ≤ Z} t^{2/3} gcd(B, t)^{1/3} ≤ σ_{-2/3}(B) Z^{5/3} ≤ τ(B) Z^{5/3}`. -/
theorem sum_rpow_two_thirds_mul_gcd_one_third_le {B : ℕ} (hB : 1 ≤ B) (Z : ℕ) :
    (∑ t ∈ Finset.Icc 1 Z,
        (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      sigmaNegTwoThirds B * (Z : ℝ) ^ (5 / 3 : ℝ)) ∧
    (sigmaNegTwoThirds B * (Z : ℝ) ^ (5 / 3 : ℝ) ≤
      (B.divisors.card : ℝ) * (Z : ℝ) ^ (5 / 3 : ℝ)) := by
  refine ⟨?_, mul_le_mul_of_nonneg_right (sigmaNegTwoThirds_le_card_divisors B) (by positivity)⟩
  rcases Nat.eq_zero_or_pos Z with rfl | hZ
  · simp [Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
  have hpt : ∀ t ∈ Finset.Icc 1 Z,
      (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
        (Z : ℝ) ^ (2 / 3 : ℝ) *
          ∑ d ∈ B.divisors, if d ∣ t then (d : ℝ) ^ (1 / 3 : ℝ) else 0 := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htZ⟩
    have ht_le_Z : (t : ℝ) ^ (2 / 3 : ℝ) ≤ (Z : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg t) (by exact_mod_cast htZ) (by norm_num)
    have hgcd_mem : Nat.gcd B t ∈ B.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left B t, by omega⟩
    have hgcd_le : ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
        ∑ d ∈ B.divisors, if d ∣ t then (d : ℝ) ^ (1 / 3 : ℝ) else 0 := by
      have hval : ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) =
          (if Nat.gcd B t ∣ t then ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ) else 0) := by
        rw [if_pos (Nat.gcd_dvd_right B t)]
      rw [hval]
      exact Finset.single_le_sum
        (f := fun d : ℕ => if d ∣ t then (d : ℝ) ^ (1 / 3 : ℝ) else 0)
        (fun d _ => by split_ifs <;> positivity) hgcd_mem
    exact mul_le_mul ht_le_Z hgcd_le (by positivity) (by positivity)
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ
  calc
    ∑ t ∈ Finset.Icc 1 Z,
        (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd B t : ℕ) : ℝ) ^ (1 / 3 : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 Z, (Z : ℝ) ^ (2 / 3 : ℝ) *
          ∑ d ∈ B.divisors, if d ∣ t then (d : ℝ) ^ (1 / 3 : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = (Z : ℝ) ^ (2 / 3 : ℝ) *
          ∑ d ∈ B.divisors,
            (d : ℝ) ^ (1 / 3 : ℝ) * (((Finset.Icc 1 Z).filter (fun t => d ∣ t)).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (Z : ℝ) ^ (2 / 3 : ℝ) *
          ∑ d ∈ B.divisors, (Z : ℝ) * (d : ℝ) ^ (-(2 / 3 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by positivity)
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        rw [card_Icc_filter_dvd_eq_div hd1 Z]
        have hdiv : ((Z / d : ℕ) : ℝ) ≤ (Z : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast (Nat.div_mul_le_self Z d)
        calc
          (d : ℝ) ^ (1 / 3 : ℝ) * ((Z / d : ℕ) : ℝ)
            ≤ (d : ℝ) ^ (1 / 3 : ℝ) * ((Z : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (Z : ℝ) * ((d : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ (-(1 : ℝ))) := by
              rw [Real.rpow_neg hd_pos.le, Real.rpow_one, div_eq_mul_inv]
              ring
          _ = (Z : ℝ) * (d : ℝ) ^ (-(2 / 3 : ℝ)) := by
              rw [← Real.rpow_add hd_pos]
              norm_num
    _ = sigmaNegTwoThirds B * (Z : ℝ) ^ (5 / 3 : ℝ) := by
        rw [← Finset.mul_sum, ← mul_assoc]
        have hZ_pow : (Z : ℝ) ^ (2 / 3 : ℝ) * (Z : ℝ) = (Z : ℝ) ^ (5 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (Z : ℝ)]
          rw [← Real.rpow_add hZ_pos]
          norm_num
        rw [hZ_pow, mul_comm]
        rfl

/-- **Floor-Error-Free One-Zero-Frequency GCD Moment:**
for every `B ≥ 1` and `Z : ℕ`, `∑_{1 ≤ t ≤ Z} gcd(B, t) / t ≤ τ(B) H_Z`. -/
theorem sum_gcd_div_le_card_divisors_mul_invSum {B : ℕ} (hB : 1 ≤ B) (Z : ℕ) :
    ∑ t ∈ Finset.Icc 1 Z, ((Nat.gcd B t : ℕ) : ℝ) / (t : ℝ) ≤
      (B.divisors.card : ℝ) * RHTower.Sieve.invSum Z := by
  have hpt : ∀ t ∈ Finset.Icc 1 Z,
      ((Nat.gcd B t : ℕ) : ℝ) / (t : ℝ) ≤
        ∑ d ∈ B.divisors, if d ∣ t then (d : ℝ) / (t : ℝ) else 0 := by
    intro t _
    have hmem : Nat.gcd B t ∈ B.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left B t, by omega⟩
    have hval : ((Nat.gcd B t : ℕ) : ℝ) / (t : ℝ) =
        (if Nat.gcd B t ∣ t then ((Nat.gcd B t : ℕ) : ℝ) / (t : ℝ) else 0) := by
      rw [if_pos (Nat.gcd_dvd_right B t)]
    rw [hval]
    exact Finset.single_le_sum
      (f := fun d : ℕ => if d ∣ t then (d : ℝ) / (t : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem
  calc
    ∑ t ∈ Finset.Icc 1 Z, ((Nat.gcd B t : ℕ) : ℝ) / (t : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 Z, ∑ d ∈ B.divisors, if d ∣ t then (d : ℝ) / (t : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ B.divisors, ∑ t ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (d : ℝ) / (t : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
    _ = ∑ d ∈ B.divisors, RHTower.Sieve.invSum (Z / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        have hrew : ∑ t ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (d : ℝ) / (t : ℝ) =
            (d : ℝ) * ∑ t ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hrew, RHTower.Sieve.sum_inv_multiples_real Z d hd1, ← mul_assoc,
          mul_one_div_cancel hdR, one_mul]
    _ ≤ ∑ _d ∈ B.divisors, RHTower.Sieve.invSum Z :=
        Finset.sum_le_sum fun d _ => RHTower.Sieve.invSum_mono (Nat.div_le_self Z d)
    _ = (B.divisors.card : ℝ) * RHTower.Sieve.invSum Z := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## §3. Multi-Fibre Nonunit Divisor Aggregation -/

/-- Pure polynomial telescoping inequality
`g^{-5/3} ≤ (3 / 2) ((g - 1)^{-2/3} - g^{-2/3})` for all `g ≥ 2`. -/
private lemma rpow_neg_five_thirds_le_telescoping {g : ℕ} (hg : 2 ≤ g) :
    (g : ℝ) ^ (-(5 / 3 : ℝ)) ≤
      (3 / 2 : ℝ) * (((g - 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) - (g : ℝ) ^ (-(2 / 3 : ℝ))) := by
  let a : ℝ := ((g - 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
  let b : ℝ := (g : ℝ) ^ (1 / 3 : ℝ)
  have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < g - 1 by omega)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hg1_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hg_pos _
  have ha3 : a ^ 3 = ((g - 1 : ℕ) : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg1_pos.le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hb3 : b ^ 3 = (g : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hdiff3 : b ^ 3 - a ^ 3 = 1 := by
    rw [ha3, hb3, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    ring
  have ha_m2 : ((g - 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) = (a ^ 2)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg1_pos.le, ← Real.rpow_neg hg1_pos.le]
    congr 1
    norm_num
  have hb_m2 : (g : ℝ) ^ (-(2 / 3 : ℝ)) = (b ^ 2)⁻¹ := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le, ← Real.rpow_neg hg_pos.le]
    congr 1
    norm_num
  have hb_m5 : (g : ℝ) ^ (-(5 / 3 : ℝ)) = (b ^ 5)⁻¹ := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le, ← Real.rpow_neg hg_pos.le]
    congr 1
    norm_num
  rw [ha_m2, hb_m2, hb_m5]
  have hpoly : 2 * a ^ 2 ≤ 3 * b ^ 3 * (b ^ 2 - a ^ 2) := by
    have hid : 3 * b ^ 3 * (b ^ 2 - a ^ 2) - 2 * a ^ 2 * (b ^ 3 - a ^ 3) =
        (b - a) ^ 2 * (3 * b ^ 3 + 6 * a * b ^ 2 + 4 * a ^ 2 * b + 2 * a ^ 3) := by ring
    have hnn : 0 ≤ (b - a) ^ 2 * (3 * b ^ 3 + 6 * a * b ^ 2 + 4 * a ^ 2 * b + 2 * a ^ 3) := by
      positivity
    rw [hdiff3, mul_one] at hid
    linarith
  have hdenom : 0 < 2 * a ^ 2 * b ^ 5 := by positivity
  rw [← sub_nonneg]
  have hrew : (3 / 2 : ℝ) * ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) - (b ^ 5)⁻¹ =
      (3 * b ^ 3 * (b ^ 2 - a ^ 2) - 2 * a ^ 2) / (2 * a ^ 2 * b ^ 5) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  rw [hrew]
  exact div_nonneg (by linarith) hdenom.le

/-- **Uniform `-5 / 3` Divisor-Sum Bound:**
for every `D ≥ 1`, `∑_{g ∣ D} g^{-5/3} ≤ 5 / 2`. -/
theorem sum_divisors_rpow_neg_five_thirds_le {D : ℕ} (hD : 1 ≤ D) :
    ∑ g ∈ D.divisors, (g : ℝ) ^ (-(5 / 3 : ℝ)) ≤ 5 / 2 := by
  have hsub : D.divisors ⊆ Finset.Icc 1 D := by
    intro g hg
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg, Nat.le_of_dvd hD (Nat.mem_divisors.mp hg).1⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  -- Bound `∑_{1 ≤ g ≤ D} g^{-5/3} ≤ 5 / 2` by separating `g = 1` and telescoping `2 ≤ g ≤ D`.
  rcases eq_or_lt_of_le hD with rfl | hD2
  · simp
    norm_num
  · obtain ⟨K, rfl⟩ : ∃ K, D = 2 + K := ⟨D - 2, by omega⟩
    have hsplit : Finset.Icc 1 (2 + K) = insert 1 (Finset.Icc 2 (2 + K)) := by
      ext g
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have htele : ∀ k : ℕ,
        ∑ g ∈ Finset.Icc 2 (2 + k),
          (((g - 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) - (g : ℝ) ^ (-(2 / 3 : ℝ))) =
          1 - ((2 + k : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
      intro k
      induction k with
      | zero =>
        simp
      | succ j ih =>
        rw [show 2 + (j + 1) = (2 + j) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
        ring
    have hsum2 :
        ∑ g ∈ Finset.Icc 2 (2 + K), (g : ℝ) ^ (-(5 / 3 : ℝ)) ≤ (3 / 2 : ℝ) := by
      calc
        ∑ g ∈ Finset.Icc 2 (2 + K), (g : ℝ) ^ (-(5 / 3 : ℝ))
          ≤ ∑ g ∈ Finset.Icc 2 (2 + K),
              (3 / 2 : ℝ) * (((g - 1 : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) - (g : ℝ) ^ (-(2 / 3 : ℝ))) :=
            Finset.sum_le_sum fun g hg =>
              rpow_neg_five_thirds_le_telescoping (Finset.mem_Icc.mp hg).1
        _ = (3 / 2 : ℝ) * (1 - ((2 + K : ℕ) : ℝ) ^ (-(2 / 3 : ℝ))) := by
            rw [← Finset.mul_sum, htele K]
        _ ≤ (3 / 2 : ℝ) := by
            have : (0 : ℝ) ≤ ((2 + K : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
            linarith
    linarith

private lemma card_divisors_div_le {D g : ℕ} (hg : g ∈ D.divisors) :
    (D / g).divisors.card ≤ D.divisors.card := by
  rcases Nat.mem_divisors.mp hg with ⟨hgd, hD0⟩
  have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
  refine Finset.card_le_card_of_injOn (fun d : ℕ => g * d) ?_ ?_
  · intro d hd
    have hd_dvd : d ∣ D / g := (Nat.mem_divisors.mp hd).1
    have hmul : g * d ∣ D := by
      calc
        g * d ∣ g * (D / g) := Nat.mul_dvd_mul_left g hd_dvd
        _ = D := Nat.mul_div_cancel' hgd
    exact Nat.mem_divisors.mpr ⟨hmul, hD0⟩
  · intro d₁ _ d₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hg_pos heq

/-- **Multi-Fibre Weil–Kloosterman Aggregation Bound:**
for every `D ≥ 1` and `X : ℕ`, summing `t^{2/3} gcd(D / g, t)^{1/3}` over all nonunit fibres
`g ∣ D` and `1 ≤ t ≤ ⌊2 X / g⌋` is bounded by `10 τ(D) X^{5/3}`. -/
theorem sum_multifibre_kloosterman_main_le {D : ℕ} (hD : 1 ≤ D) (X : ℕ) :
    ∑ g ∈ D.divisors,
        ∑ t ∈ Finset.Icc 1 ((2 * X) / g),
          (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd (D / g) t : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      10 * (D.divisors.card : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) := by
  have h2_53 : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 := by
    calc
      (2 : ℝ) ^ (5 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hper_g : ∀ g ∈ D.divisors,
      ∑ t ∈ Finset.Icc 1 ((2 * X) / g),
          (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd (D / g) t : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
        4 * (D.divisors.card : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ)) := by
    intro g hg
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hDg1 : 1 ≤ D / g := Nat.div_pos (Nat.le_of_dvd hD (Nat.mem_divisors.mp hg).1) hg1
    obtain ⟨h1, h2⟩ := sum_rpow_two_thirds_mul_gcd_one_third_le hDg1 ((2 * X) / g)
    have htau_le : ((D / g).divisors.card : ℝ) ≤ (D.divisors.card : ℝ) := by
      exact_mod_cast card_divisors_div_le hg
    have hdiv_le : (((2 * X) / g : ℕ) : ℝ) ≤ (2 * (X : ℝ)) / (g : ℝ) := by
      rw [le_div_iff₀ hg_pos]
      have := Nat.div_mul_le_self (2 * X) g
      exact_mod_cast this
    have hrpow_le :
        (((2 * X) / g : ℕ) : ℝ) ^ (5 / 3 : ℝ) ≤
          4 * (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ)) := by
      calc
        (((2 * X) / g : ℕ) : ℝ) ^ (5 / 3 : ℝ)
          ≤ ((2 * (X : ℝ)) / (g : ℝ)) ^ (5 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by norm_num)
        _ = (2 : ℝ) ^ (5 / 3 : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg X),
              Real.inv_rpow hg_pos.le, Real.rpow_neg hg_pos.le]
        _ ≤ 4 * (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ)) := by
            have : 0 ≤ (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ)) := by positivity
            nlinarith
    calc
      ∑ t ∈ Finset.Icc 1 ((2 * X) / g),
          (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd (D / g) t : ℕ) : ℝ) ^ (1 / 3 : ℝ)
        ≤ ((D / g).divisors.card : ℝ) * (((2 * X) / g : ℕ) : ℝ) ^ (5 / 3 : ℝ) := h1.trans h2
      _ ≤ (D.divisors.card : ℝ) * (4 * (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ))) :=
          mul_le_mul htau_le hrpow_le (by positivity) (Nat.cast_nonneg _)
      _ = 4 * (D.divisors.card : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ)) := by ring
  calc
    ∑ g ∈ D.divisors,
        ∑ t ∈ Finset.Icc 1 ((2 * X) / g),
          (t : ℝ) ^ (2 / 3 : ℝ) * ((Nat.gcd (D / g) t : ℕ) : ℝ) ^ (1 / 3 : ℝ)
      ≤ ∑ g ∈ D.divisors,
          4 * (D.divisors.card : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) * (g : ℝ) ^ (-(5 / 3 : ℝ)) :=
        Finset.sum_le_sum hper_g
    _ = (4 * (D.divisors.card : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ)) *
          ∑ g ∈ D.divisors, (g : ℝ) ^ (-(5 / 3 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ (4 * (D.divisors.card : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ)) * (5 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_divisors_rpow_neg_five_thirds_le hD) (by positivity)
    _ = 10 * (D.divisors.card : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) := by ring

/-- **Multi-Fibre One-Zero-Frequency Aggregation Bound:**
for every `D ≥ 1` and `X : ℕ`,
`∑_{g ∣ D} ∑_{1 ≤ t ≤ ⌊2 X / g⌋} gcd(D / g, t) / t ≤ τ(D)^2 H_{2 X}`. -/
theorem sum_multifibre_zero_freq_le {D : ℕ} (hD : 1 ≤ D) (X : ℕ) :
    ∑ g ∈ D.divisors,
        ∑ t ∈ Finset.Icc 1 ((2 * X) / g), ((Nat.gcd (D / g) t : ℕ) : ℝ) / (t : ℝ) ≤
      ((D.divisors.card : ℝ) ^ 2) * RHTower.Sieve.invSum (2 * X) := by
  calc
    ∑ g ∈ D.divisors,
        ∑ t ∈ Finset.Icc 1 ((2 * X) / g), ((Nat.gcd (D / g) t : ℕ) : ℝ) / (t : ℝ)
      ≤ ∑ _g ∈ D.divisors, (D.divisors.card : ℝ) * RHTower.Sieve.invSum (2 * X) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hDg1 : 1 ≤ D / g := Nat.div_pos (Nat.le_of_dvd hD (Nat.mem_divisors.mp hg).1) hg1
        refine (sum_gcd_div_le_card_divisors_mul_invSum hDg1 ((2 * X) / g)).trans ?_
        exact mul_le_mul
          (by exact_mod_cast card_divisors_div_le hg)
          (RHTower.Sieve.invSum_mono (Nat.div_le_self (2 * X) g))
          (RHTower.Sieve.invSum_nonneg _)
          (Nat.cast_nonneg _)
    _ = ((D.divisors.card : ℝ) ^ 2) * RHTower.Sieve.invSum (2 * X) := by
        rw [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

/-! ## §4. Sharp `X^{11/6}` Rectangular Bracketing Barrier and `K = max(1, ⌊X^{1/6}⌋₊)` Attainment -/

/-- **Exact AM–GM `X^{11/6}` Rectangular Bracketing Lower Bound:**
for every `X ≥ 1` and every `K > 0`, `2 X^{11/6} ≤ K X^{5/3} + X^2 / K`. -/
theorem two_mul_rpow_eleven_sixths_le_kloosterman_plus_bracket
    {X K : ℝ} (hX : 1 ≤ X) (hK : 0 < K) :
    2 * X ^ (11 / 6 : ℝ) ≤ K * X ^ (5 / 3 : ℝ) + X ^ 2 / K := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let u : ℝ := Real.sqrt (K * X ^ (5 / 3 : ℝ))
  let v : ℝ := Real.sqrt (X ^ 2 / K)
  have hu2 : u ^ 2 = K * X ^ (5 / 3 : ℝ) := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = X ^ 2 / K := Real.sq_sqrt (by positivity)
  have huv : u * v = X ^ (11 / 6 : ℝ) := by
    dsimp only [u, v]
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (K * X ^ (5 / 3 : ℝ)) * (X ^ 2 / K) = (X ^ (11 / 6 : ℝ)) ^ 2 := by
      have hcancel : (K * X ^ (5 / 3 : ℝ)) * (X ^ 2 / K) = X ^ (5 / 3 : ℝ) * X ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        field_simp [hK.ne']
      rw [hcancel, ← Real.rpow_add hX_pos, ← Real.rpow_natCast,
        ← Real.rpow_mul hX_pos.le]
      norm_num
    rw [hprod, Real.sqrt_sq (by positivity)]
  nlinarith [sq_nonneg (u - v)]

/-- Optimal sixth-root rectangle partition count `K(X) = max(1, ⌊X^{1/6}⌋₊)`. -/
def sixthRootPartitionCount (X : ℕ) : ℕ :=
  max 1 ⌊(X : ℝ) ^ (1 / 6 : ℝ)⌋₊

/-- **Sharp `4 X^{11/6}` Rectangular Bracketing Attainment:**
at `K(X) = max(1, ⌊X^{1/6}⌋₊)`, for every integer `X ≥ 1`,
`K(X) X^{5/3} + X^2 / K(X) + K(X) X ≤ 4 X^{11/6}`. -/
theorem kloosterman_plus_bracket_at_sixth_root_le {X : ℕ} (hX : 1 ≤ X) :
    (sixthRootPartitionCount X : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) +
      (X : ℝ) ^ 2 / (sixthRootPartitionCount X : ℝ) +
      (sixthRootPartitionCount X : ℝ) * (X : ℝ) ≤
        4 * (X : ℝ) ^ (11 / 6 : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  have hrpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) :=
    Real.one_le_rpow hX1 (by norm_num)
  have hfloor_ge1 : 1 ≤ ⌊(X : ℝ) ^ (1 / 6 : ℝ)⌋₊ :=
    Nat.one_le_floor_iff ((X : ℝ) ^ (1 / 6 : ℝ)) |>.mpr hrpow_ge1
  have hK_eq : sixthRootPartitionCount X = ⌊(X : ℝ) ^ (1 / 6 : ℝ)⌋₊ :=
    max_eq_right hfloor_ge1
  have hK_pos : (0 : ℝ) < (sixthRootPartitionCount X : ℝ) := by
    rw [hK_eq]
    exact_mod_cast hfloor_ge1
  have hK_le : (sixthRootPartitionCount X : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
    rw [hK_eq]
    exact Nat.floor_le (by positivity)
  have hK_gt_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) ≤ (sixthRootPartitionCount X : ℝ) := by
    rw [hK_eq]
    have hlt : (X : ℝ) ^ (1 / 6 : ℝ) < (⌊(X : ℝ) ^ (1 / 6 : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hf1 : (1 : ℝ) ≤ (⌊(X : ℝ) ^ (1 / 6 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfloor_ge1
    linarith
  have ht1 : (sixthRootPartitionCount X : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) ≤ (X : ℝ) ^ (11 / 6 : ℝ) := by
    calc
      (sixthRootPartitionCount X : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ)
        ≤ (X : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (5 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (X : ℝ) ^ ((1 / 6 : ℝ) + (5 / 3 : ℝ)) := by rw [← Real.rpow_add hX_pos]
      _ = (X : ℝ) ^ (11 / 6 : ℝ) := by norm_num
  have ht2 : (X : ℝ) ^ 2 / (sixthRootPartitionCount X : ℝ) ≤ 2 * (X : ℝ) ^ (11 / 6 : ℝ) := by
    rw [div_le_iff₀ hK_pos]
    calc
      (X : ℝ) ^ 2 = (X : ℝ) ^ (2 : ℝ) := (Real.rpow_two (X : ℝ)).symm
      _ = (X : ℝ) ^ ((11 / 6 : ℝ) + (1 / 6 : ℝ)) := by norm_num
      _ = 2 * (X : ℝ) ^ (11 / 6 : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ)) := by
          rw [Real.rpow_add hX_pos]
          ring
      _ ≤ 2 * (X : ℝ) ^ (11 / 6 : ℝ) * (sixthRootPartitionCount X : ℝ) :=
          mul_le_mul_of_nonneg_left hK_gt_half (by positivity)
  have ht3 : (sixthRootPartitionCount X : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ (11 / 6 : ℝ) := by
    calc
      (sixthRootPartitionCount X : ℝ) * (X : ℝ)
        ≤ (X : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hK_le hX_pos.le
      _ = (X : ℝ) ^ (7 / 6 : ℝ) := by
          rw [← Real.rpow_add hX_pos]
          norm_num
      _ ≤ (X : ℝ) ^ (11 / 6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  linarith

#print axioms pointwise_gcd_majorant_quadratic
#print axioms lcm_shift_gcd_kloosterman_quadratic
#print axioms sum_rpow_two_thirds_mul_gcd_one_third_le
#print axioms sum_gcd_div_le_card_divisors_mul_invSum
#print axioms sum_divisors_rpow_neg_five_thirds_le
#print axioms sum_multifibre_kloosterman_main_le
#print axioms sum_multifibre_zero_freq_le
#print axioms two_mul_rpow_eleven_sixths_le_kloosterman_plus_bracket
#print axioms kloosterman_plus_bracket_at_sixth_root_le

end
end GaloisForLFunctions.Goldbach.Dilation
