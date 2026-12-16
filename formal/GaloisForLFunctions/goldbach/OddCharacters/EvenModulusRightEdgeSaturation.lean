import GaloisForLFunctions.goldbach.OddCharacters.RightHalfPlaneDilationAndConvexityBarrier
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Even-Modulus Right-Half-Plane Saturation and `betaModel` Scale Separation

`OddModulusParitySaturation` established `Θ(𝔖(N) N^{-2a})` operator-norm saturation using odd
targets `N_r = 2^(r + 1) + 1`, while `RightHalfPlaneDilationAndConvexityBarrier` proved the
uniform upper bound
`‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ ≤ C₁(η) (1 + log(n + 1)) (n + 1)^{-(1 + η)}`
across `Re s, Re z ≥ 1 / 2 + η` together with the Three-Lines convexity deficit law.

This module proves that the `(1 + log N) N^{-(1 + η)}` right-half-plane off-diagonal envelope is
saturated up to a constant factor on **even** Goldbach moduli `N = 2 M` — both with and without
quartic Hardy vertical damping — and cannot be cancelled by `betaModel`:

1. **Cofinal even saturation witness moduli (`IsEvenSaturationWitness`,
   `exists_evenSaturationWitness_ge`):**
   Using Dirichlet's theorem modulo `35` (`p ≡ 6 [MOD 35]`), for every `B : ℕ` there exists
   `M : ℕ` with `B ≤ 2 M`, `2 ∣ 2 M`, `¬ 3 ∣ 2 M`, `10000 ≤ 2 M`, `Nat.Prime (2 M + 3)`, and
   `¬ IsPrimePow (2 M - 3)` (since `35 ∣ (2 M - 3)` forces both `5` and `7` to divide `2 M - 3`,
   annihilating `Λ(2 M - 3) = 0`).

2. **Deep-right-half-plane `(3, N + 3)` dominance at `(29 / 2, 29 / 2)`
   (`norm_characterKernel_sub_diagonalSeries_twentyNineHalves_ge`):**
   On every even witness modulus `N`, the competing `q = 1` sum-congruence pair `(3, N - 3)`
   vanishes identically while `(3, N + 3)` and `(N + 3, 3)` contribute
   `2 (log 3) log(N + 3) / (3^15 (N + 3)^15)`, strictly dominating all higher quotient shells
   `q ≥ 2` and all odd rows `a ≥ 5` to give
   `‖characterKernel N (29 / 2) (29 / 2) - diagonalSeries N 29‖ ≥ (1 / (4 * 3^15)) (1 + log N) N^{-15}`.

3. **Reverse Hadamard Three-Lines `Ω_η((1 + log(2 M)) (2 M)^{-(1 + η)})` right-edge saturation
   (`exists_even_damped_right_edge_lower_bound`,
   `exists_even_undamped_right_edge_lower_bound`):**
   Applying Hadamard Three-Lines on `[1 / 2 + η, 39 / 2]` (`0 < η < 14`) at `z = 29 / 2` to the
   quartically Hardy-damped holomorphic slice
   `ζ ↦ (characterKernel (2 M) ζ (conj ζ) - diagonalSeries (2 M) (ζ + ζ)) / (1 + ζ)^4`
   transfers the interior lower bound backward against the `O((1 + log(2 M)) (2 M)^{-20})` bound
   on `Re ζ = 39 / 2` (using the exact identity `(1 - θ) (1 + η) + 20 θ = 15`), proving that both
   the damped and undamped vertical-line suprema on `Re ζ = 1 / 2 + η` are
   `≥ c_edge(η) (1 + log(2 M)) (2 M)^{-(1 + η)}`.

4. **Uniform right-half-plane `O_u(𝔖(N) N^{-2u})` subdominance of `betaModel`
   (`norm_betaModel_real_le`):**
   Across every real `u > 1 / 2`, `‖betaModel N u u‖ ≤ C_beta(u) 𝔖(N) N^{-2u}`, showing that on
   `u = 1 / 2 + η` (`η > 0`), `betaModel` decays at the strictly faster exponent `-(1 + 2 η)`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Filter Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open BezoutValuationIncidence
open scoped BigOperators ComplexConjugate Classical

noncomputable section
set_option autoImplicit false

/-! ## Part I: Cofinal Even Witness Moduli via Dirichlet Primes `p ≡ 6 (mod 35)` -/

/-- Arithmetic witness predicate for an even modulus `N` on which the `q = 1` difference pair
`(3, N + 3)` is prime while the competing `q = 1` sum pair `(3, N - 3)` is non-prime-power. -/
def IsEvenSaturationWitness (N : ℕ) : Prop :=
  2 ∣ N ∧ ¬ (3 ∣ N) ∧ 10000 ≤ N ∧ Nat.Prime (N + 3) ∧ ¬ IsPrimePow (N - 3)

private lemma coprime_six_thirtyFive : Nat.Coprime 6 35 := by
  refine Nat.coprime_of_dvd' fun p _ hp6 hp35 => ?_
  have hp36 : p ∣ 36 := by
    have h := dvd_mul_of_dvd_right hp6 6
    simpa using h
  have hp1 : p ∣ 36 - 35 := Nat.dvd_sub hp36 hp35
  simpa using hp1

private lemma coprime_seven_five : Nat.Coprime 7 5 := by
  refine Nat.coprime_of_dvd' fun p _ hp7 hp5 => ?_
  have hp21 : p ∣ 21 := by
    have h := dvd_mul_of_dvd_right hp7 3
    simpa using h
  have hp20 : p ∣ 20 := by
    have h := dvd_mul_of_dvd_right hp5 4
    simpa using h
  have hp1 : p ∣ 21 - 20 := Nat.dvd_sub hp21 hp20
  simpa using hp1

/-- **Cofinal existence of even saturation witness moduli:** for every threshold `B : ℕ`, there
exists `M : ℕ` with `B ≤ 2 M` and `IsEvenSaturationWitness (2 M)`. -/
theorem exists_evenSaturationWitness_ge (B : ℕ) :
    ∃ M : ℕ, B ≤ 2 * M ∧ IsEvenSaturationWitness (2 * M) := by
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (B + 3) 10003)
      (q := 35) (a := 6) (by omega) coprime_six_thirtyFive
  have hp_B : B + 3 < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_10003 : 10003 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hp_not_even : ¬ (2 ∣ p) := by
    intro h2
    rcases (Nat.dvd_prime hp_prime).mp h2 with h | h <;> omega
  let M : ℕ := (p - 3) / 2
  have h2M_eq : 2 * M = p - 3 := by
    dsimp only [M]
    have hmod2 : p % 2 = 1 := by
      by_contra hne
      apply hp_not_even
      exact ⟨p / 2, by omega⟩
    omega
  refine ⟨M, by omega, ⟨M, rfl⟩, ?_, by omega, ?_, ?_⟩
  · intro h3
    have h3p : 3 ∣ p := by
      have hsum : 2 * M + 3 = p := by omega
      rw [← hsum]
      exact dvd_add h3 dvd_rfl
    rcases (Nat.dvd_prime hp_prime).mp h3p with h | h <;> omega
  · have hsum : 2 * M + 3 = p := by omega
    rwa [hsum]
  · intro hpp
    change p % 35 = 6 % 35 at hp_mod
    have hsub : 2 * M - 3 = p - 6 := by omega
    rw [hsub] at hpp
    have h5 : 5 ∣ (p - 6) := ⟨7 * (p / 35), by omega⟩
    have h7 : 7 ∣ (p - 6) := ⟨5 * (p / 35), by omega⟩
    obtain ⟨q, e, hq, _he, hqe⟩ := (isPrimePow_nat_iff (p - 6)).mp hpp
    rw [← hqe] at h5 h7
    have h5q : 5 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5
    rcases (Nat.dvd_prime hq).mp h5q with h1 | rfl
    · omega
    · have hcop : Nat.Coprime 7 (5 ^ e) := coprime_seven_five.pow_right e
      have h71 : 7 ∣ 1 := by
        have hd := Nat.dvd_gcd (dvd_refl 7) h7
        rwa [hcop.gcd_eq_one] at hd
      omega

/-! ## Part II: Deep-Right-Half-Plane `(3, N + 3)` Dominance at `(29 / 2, 29 / 2)` -/

/-- Real Dirichlet term of `characterKernel N (29 / 2) (29 / 2) - diagonalSeries N 29`
(where `1 / 2 + 29 / 2 = 15`). -/
private def realOffDiag15 (N k m : ℕ) : ℝ :=
  offDiagonalCoeff N k m / (((k : ℝ) ^ 15) * ((m : ℝ) ^ 15))

/-- Dominant `q = 1` difference-congruence pair `{(3, N + 3), (N + 3, 3)}`. -/
private def domOffDiag15 (N k m : ℕ) : ℝ :=
  if (k = 3 ∧ m = N + 3) ∨ (k = N + 3 ∧ m = 3) then realOffDiag15 N k m else 0

/-- Nonnegative magnitude of the remaining off-diagonal terms outside `{(3, N + 3), (N + 3, 3)}`. -/
private def remOffDiag15 (N k m : ℕ) : ℝ :=
  |realOffDiag15 N k m - domOffDiag15 N k m|

/-- Upper-triangular difference-congruence tail majorant (`3 ≤ a < b`, `(a, b) ≠ (3, N + 3)`,
`N ∣ b - a`). -/
private def upperTailDiff15 (N a b : ℕ) : ℝ :=
  if 3 ≤ a ∧ a < b ∧ ¬ (a = 3 ∧ b = N + 3) ∧ N ∣ b - a then
    (Λ a / (a : ℝ) ^ 15) * (Λ b / (b : ℝ) ^ 15)
  else 0

/-- Upper-triangular sum-congruence head majorant (`3 ≤ a < b`, `b ≠ N - 3`, `N ∣ a + b`,
`6 a ≤ a + b`). -/
private def upperTailSumHead15 (N a b : ℕ) : ℝ :=
  if 3 ≤ a ∧ a < b ∧ b ≠ N - 3 ∧ N ∣ a + b ∧ 6 * a ≤ a + b then
    (Λ a / (a : ℝ) ^ 15) * (Λ b / (b : ℝ) ^ 15)
  else 0

/-- Upper-triangular sum-congruence middle majorant (`3 ≤ a < b`, `N ∣ a + b`, `a + b < 6 a`). -/
private def upperTailSumMid15 (N a b : ℕ) : ℝ :=
  if 3 ≤ a ∧ a < b ∧ N ∣ a + b ∧ a + b < 6 * a then
    (Λ a / (a : ℝ) ^ 15) * (Λ b / (b : ℝ) ^ 15)
  else 0

/-- 1D majorant `m ↦ Λ(m) / m^15` (`0` at `m = 0`), summable across `ℕ`. -/
private def mangoldtPow15 (m : ℕ) : ℝ :=
  if m = 0 then 0 else Λ m / (m : ℝ) ^ 15

private lemma mangoldtPow15_nonneg (m : ℕ) : 0 ≤ mangoldtPow15 m := by
  unfold mangoldtPow15
  split_ifs
  · exact le_rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

private lemma log_five_lt_two : Real.log 5 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 5)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith only [he, he2]

/-- Elementary `1 / m^14 ≤ 1 / (m - 1)^13 - 1 / m^13` telescoping step for `m ≥ 2` via
`(m + 1) (m - 1)^13 ≤ (m^2 - 1) m^12 ≤ m^14`. -/
private lemma inv_pow14_le_sub_inv_pow13 {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / ((m : ℝ) ^ 14) ≤
      (1 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 13) - (1 : ℝ) / ((m : ℝ) ^ 13) := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpoly_nat : (m + 1) * (m - 1) ^ 13 ≤ m ^ 14 := by
    have hpow : (m - 1) ^ 12 ≤ m ^ 12 := Nat.pow_le_pow_left (by omega) 12
    calc
      (m + 1) * (m - 1) ^ 13
        = ((m + 1) * (m - 1)) * (m - 1) ^ 12 := by
          rw [show (13 : ℕ) = 12 + 1 by rfl, pow_succ]
          ring
      _ ≤ ((m + 1) * (m - 1)) * m ^ 12 := Nat.mul_le_mul_left _ hpow
      _ ≤ (m * m) * m ^ 12 := by
          refine Nat.mul_le_mul_right (m ^ 12) ?_
          have hsq : (m + 1) * (m - 1) + 1 = m * m := by
            zify [show 1 ≤ m by omega]
            ring
          omega
      _ = m ^ 14 := by ring
  have hpoly_real : ((m : ℝ) + 1) * ((m - 1 : ℕ) : ℝ) ^ 13 ≤ (m : ℝ) ^ 14 := by
    exact_mod_cast hpoly_nat
  rw [div_sub_div (1 : ℝ) (1 : ℝ) (pow_ne_zero 13 hm1_pos.ne') (pow_ne_zero 13 hm_pos.ne'),
    div_le_div_iff₀ (pow_pos hm_pos 14) (mul_pos (pow_pos hm1_pos 13) (pow_pos hm_pos 13))]
  have hfactor :
      (((1 : ℝ) * ((m : ℝ) ^ 13) - (((m - 1 : ℕ) : ℝ) ^ 13) * 1) * ((m : ℝ) ^ 14)) -
        (1 : ℝ) * ((((m - 1 : ℕ) : ℝ) ^ 13) * ((m : ℝ) ^ 13)) =
      ((m : ℝ) ^ 13) * ((m : ℝ) ^ 14 - ((m : ℝ) + 1) * (((m - 1 : ℕ) : ℝ) ^ 13)) := by
    ring
  have hnn : 0 ≤ ((m : ℝ) ^ 13) * ((m : ℝ) ^ 14 - ((m : ℝ) + 1) * (((m - 1 : ℕ) : ℝ) ^ 13)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hpoly_real)
  linarith only [hfactor, hnn]

/-- Finite range telescoping `∑_{m < n} 1_{K ≤ m} / m^14 ≤ 1 / (K - 1)^13` for `K ≥ 2`. -/
private lemma sum_range_inv_pow14_ge_le {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    (∑ m ∈ Finset.range n, if K ≤ m then (1 : ℝ) / ((m : ℝ) ^ 14) else 0) ≤
      (1 : ℝ) / (((K - 1 : ℕ) : ℝ) ^ 13) := by
  suffices hstep : ∀ n : ℕ,
      (∑ m ∈ Finset.range n, if K ≤ m then (1 : ℝ) / ((m : ℝ) ^ 14) else 0) ≤
        if n ≤ K then 0
        else (1 : ℝ) / (((K - 1 : ℕ) : ℝ) ^ 13) - (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 13) by
    refine (hstep n).trans ?_
    split_ifs
    · positivity
    · have : (0 : ℝ) ≤ (1 : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 13) := by positivity
      linarith
  intro m
  induction m with
  | zero =>
    simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    by_cases hj1 : j + 1 ≤ K
    · have hjK : j ≤ K := by omega
      have hnot : ¬ (K ≤ j) := by omega
      rw [if_pos hj1, if_neg hnot, add_zero]
      rwa [if_pos hjK] at ih
    · rw [if_neg hj1]
      by_cases hj_eq : j = K
      · subst hj_eq
        rw [if_pos le_rfl] at ih
        rw [if_pos le_rfl]
        have hinv := inv_pow14_le_sub_inv_pow13 hK
        have hsub1 : j + 1 - 1 = j := by omega
        rw [hsub1]
        linarith only [ih, hinv]
      · have hj_gt : K < j := by omega
        have hnot_le : ¬ (j ≤ K) := by omega
        rw [if_neg hnot_le] at ih
        rw [if_pos hj_gt.le]
        have hinv := inv_pow14_le_sub_inv_pow13 (show 2 ≤ j by omega)
        have hsub1 : j + 1 - 1 = j := by omega
        rw [hsub1]
        linarith only [ih, hinv]

/-- Infinite tail telescoping `∑'_{m : ℕ} 1_{K ≤ m} / m^14 ≤ 1 / (K - 1)^13` for `K ≥ 2`, plus
summability of the indicator tail. -/
private lemma summable_and_tsum_inv_pow14_ge_le {K : ℕ} (hK : 2 ≤ K) :
    Summable (fun m : ℕ => if K ≤ m then (1 : ℝ) / ((m : ℝ) ^ 14) else 0) ∧
      (∑' m : ℕ, if K ≤ m then (1 : ℝ) / ((m : ℝ) ^ 14) else 0) ≤
        (1 : ℝ) / (((K - 1 : ℕ) : ℝ) ^ 13) := by
  have hnn : ∀ m : ℕ, 0 ≤ (if K ≤ m then (1 : ℝ) / ((m : ℝ) ^ 14) else 0) := fun m => by
    split_ifs <;> positivity
  exact ⟨summable_of_sum_range_le hnn (sum_range_inv_pow14_ge_le hK),
    Real.tsum_le_of_sum_range_le hnn (sum_range_inv_pow14_ge_le hK)⟩

private lemma summable_mangoldtPow15 : Summable mangoldtPow15 := by
  obtain ⟨hsum2, _⟩ := summable_and_tsum_inv_pow14_ge_le (K := 2) (by norm_num)
  refine hsum2.of_nonneg_of_le mangoldtPow15_nonneg fun m => ?_
  by_cases hm2 : 2 ≤ m
  · rw [if_pos hm2, mangoldtPow15, if_neg (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hlog_le : Λ m ≤ (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hm_pos
      linarith [vonMangoldt_le_log (n := m)]
    calc
      Λ m / (m : ℝ) ^ 15 ≤ (m : ℝ) / (m : ℝ) ^ 15 :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = (1 : ℝ) / ((m : ℝ) ^ 14) := by
        rw [show (15 : ℕ) = 14 + 1 by rfl, pow_succ]
        field_simp [hm_pos.ne']
  · have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · simp [mangoldtPow15]
    · simp [mangoldtPow15]

/-- Calculus-free antitonicity bound: whenever `N ≥ 10000`, `q ≥ 1`, and `5 b ≥ 4 q (N + 3)`,
`Λ(b) / b^15 ≤ (5 / 4)^15 * (1 / q^14) * (log(N + 3) / (N + 3)^15)`. -/
private lemma mangoldt_div_pow15_le_of_four_fifths_le {N q b : ℕ}
    (hN : 10000 ≤ N) (hq : 1 ≤ q) (h5b : 4 * q * (N + 3) ≤ 5 * b) :
    Λ b / (b : ℝ) ^ 15 ≤
      ((5 / 4 : ℝ) ^ 15) * ((1 : ℝ) / ((q : ℝ) ^ 14)) *
        (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15)) := by
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hN3_ge : (10003 : ℝ) ≤ ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (show 10003 ≤ N + 3 by omega)
  let B : ℝ := (4 / 5 : ℝ) * (q : ℝ) * ((N + 3 : ℕ) : ℝ)
  have hB_ge3 : (3 : ℝ) ≤ B := by
    dsimp only [B]
    nlinarith only [hqR_ge1, hN3_ge]
  have hB_pos : 0 < B := by linarith only [hB_ge3]
  have hB_le_b : B ≤ (b : ℝ) := by
    have hreal : (4 : ℝ) * (q : ℝ) * ((N + 3 : ℕ) : ℝ) ≤ 5 * (b : ℝ) := by exact_mod_cast h5b
    dsimp only [B]
    linarith only [hreal]
  have hb_pos : (0 : ℝ) < (b : ℝ) := hB_pos.trans_le hB_le_b
  have hlogB_ge1 : (1 : ℝ) ≤ Real.log B :=
    one_lt_log_three.le.trans (Real.log_le_log (by norm_num) hB_ge3)
  let t : ℝ := (b : ℝ) / B
  have ht1 : 1 ≤ t := (one_le_div hB_pos).mpr hB_le_b
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hb_eq : (b : ℝ) = t * B := (div_mul_cancel₀ (b : ℝ) hB_pos.ne').symm
  have hlogt : Real.log t ≤ (t - 1) * Real.log B := by
    have h1 : Real.log t ≤ t - 1 := by
      have h0 := Real.log_le_sub_one_of_pos ht_pos
      linarith only [h0]
    have h2 : (t - 1) * 1 ≤ (t - 1) * Real.log B :=
      mul_le_mul_of_nonneg_left hlogB_ge1 (sub_nonneg.mpr ht1)
    linarith only [h1, h2]
  have ht_pow : t ≤ t ^ 15 := le_self_pow₀ ht1 (by omega)
  have hlogb_le : Real.log (b : ℝ) ≤ t ^ 15 * Real.log B := by
    have hadd : Real.log (b : ℝ) = Real.log t + Real.log B := by
      rw [hb_eq, Real.log_mul ht_pos.ne' hB_pos.ne']
    have h1 : Real.log (b : ℝ) ≤ t * Real.log B := by linarith only [hadd, hlogt]
    exact h1.trans (mul_le_mul_of_nonneg_right ht_pow (zero_le_one.trans hlogB_ge1))
  have hstep1 : Λ b / (b : ℝ) ^ 15 ≤ Real.log B / B ^ 15 := by
    have hv : Λ b / (b : ℝ) ^ 15 ≤ Real.log (b : ℝ) / (b : ℝ) ^ 15 :=
      div_le_div_of_nonneg_right vonMangoldt_le_log (by positivity)
    refine hv.trans ?_
    calc
      Real.log (b : ℝ) / (b : ℝ) ^ 15
        ≤ (t ^ 15 * Real.log B) / (t * B) ^ 15 := by
          rw [← hb_eq]
          exact div_le_div_of_nonneg_right hlogb_le (by positivity)
      _ = Real.log B / B ^ 15 := by
          rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 15 ht_pos.ne')]
  have hlogN3_ge1 : (1 : ℝ) ≤ Real.log ((N + 3 : ℕ) : ℝ) :=
    one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by linarith only [hN3_ge]))
  have hB_le_qN3 : B ≤ (q : ℝ) * ((N + 3 : ℕ) : ℝ) := by
    dsimp only [B]
    nlinarith only [hqR_ge1, hN3_ge]
  have hlogB_le : Real.log B ≤ (q : ℝ) * Real.log ((N + 3 : ℕ) : ℝ) := by
    have h1 : Real.log B ≤ Real.log (q : ℝ) + Real.log ((N + 3 : ℕ) : ℝ) :=
      (Real.log_le_log hB_pos hB_le_qN3).trans_eq (Real.log_mul (by positivity) (by positivity))
    have hlogq : Real.log (q : ℝ) ≤ ((q : ℝ) - 1) * Real.log ((N + 3 : ℕ) : ℝ) := by
      have hq1 : Real.log (q : ℝ) ≤ (q : ℝ) - 1 := by
        have h0 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hqR_ge1)
        linarith only [h0]
      have hq2 : ((q : ℝ) - 1) * 1 ≤ ((q : ℝ) - 1) * Real.log ((N + 3 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlogN3_ge1 (sub_nonneg.mpr hqR_ge1)
      linarith only [hq1, hq2]
    linarith only [h1, hlogq]
  refine hstep1.trans ?_
  calc
    Real.log B / B ^ 15
      ≤ ((q : ℝ) * Real.log ((N + 3 : ℕ) : ℝ)) / B ^ 15 :=
        div_le_div_of_nonneg_right hlogB_le (by positivity)
    _ = ((5 / 4 : ℝ) ^ 15) * ((1 : ℝ) / ((q : ℝ) ^ 14)) *
          (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15)) := by
        dsimp only [B]
        rw [mul_pow, mul_pow, show (15 : ℕ) = 14 + 1 by rfl, pow_succ (q : ℝ) 14]
        field_simp [hqR_ge1, hN3_ge]
        ring

/-- Identification of `offDiagonalTerm N (29 / 2) (29 / 2) k m` with `((realOffDiag15 N k m : ℝ) : ℂ)`. -/
private lemma offDiagonalTerm_twentyNineHalves_eq (N k m : ℕ) :
    offDiagonalTerm N (29 / 2 : ℂ) (29 / 2 : ℂ) k m = ((realOffDiag15 N k m : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [offDiagonalTerm, realOffDiag15, offDiagonalCoeff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [offDiagonalTerm, realOffDiag15, offDiagonalCoeff]
  have hconj : conj (29 / 2 : ℂ) = (29 / 2 : ℂ) := by
    simpa using (Complex.conj_ofReal (29 / 2 : ℝ))
  have hexp : ((1 / 2 : ℂ) + (29 / 2 : ℂ)) = ((15 : ℕ) : ℂ) := by norm_num
  unfold offDiagonalTerm realOffDiag15
  rw [hconj, hexp, Complex.cpow_natCast, Complex.cpow_natCast]
  push_cast
  rfl

/-- Exact evaluation of `realOffDiag15 N 3 (N + 3)` and `realOffDiag15 N (N + 3) 3` on an even
witness modulus `N`. -/
private lemma realOffDiag15_three_pair_eq {N : ℕ} (hw : IsEvenSaturationWitness N) :
    realOffDiag15 N 3 (N + 3) =
      (Real.log 3 * Real.log ((N + 3 : ℕ) : ℝ)) /
        (((3 : ℝ) ^ 15) * (((N + 3 : ℕ) : ℝ) ^ 15)) ∧
    realOffDiag15 N (N + 3) 3 =
      (Real.log 3 * Real.log ((N + 3 : ℕ) : ℝ)) /
        (((3 : ℝ) ^ 15) * (((N + 3 : ℕ) : ℝ) ^ 15)) := by
  rcases hw with ⟨_h2, hnot3, hN10000, hpN3, _hnpp⟩
  have hcop3 : Nat.Coprime 3 N := Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr hnot3
  have hcopN3 : Nat.Coprime (N + 3) N := by
    rw [Nat.coprime_self_add_left]
    exact hcop3
  have hmod_eq : ((3 : ℕ) : ZMod N) = ((N + 3 : ℕ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_self, zero_add]
  have hnot_neg1 : ¬ (-((3 : ℕ) : ZMod N) = ((N + 3 : ℕ) : ZMod N)) := by
    intro hneg
    have hz : ((3 + (N + 3) : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_add]
      linear_combination -hneg
    have hdvd : N ∣ (N + 6) := by
      have h1 := (ZMod.natCast_eq_zero_iff (3 + (N + 3)) N).mp hz
      simpa [show 3 + (N + 3) = N + 6 by omega] using h1
    have hdvd6 : N ∣ 6 := (Nat.dvd_add_right (dvd_refl N)).mp hdvd
    have hle6 : N ≤ 6 := Nat.le_of_dvd (by omega) hdvd6
    omega
  have hnot_neg2 : ¬ (-((N + 3 : ℕ) : ZMod N) = ((3 : ℕ) : ZMod N)) := by
    intro hneg
    apply hnot_neg1
    linear_combination hneg
  have hΛ3 : Λ 3 = Real.log 3 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
    norm_num
  have hΛN3 : Λ (N + 3) = Real.log ((N + 3 : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_apply_prime hpN3
  constructor
  · unfold realOffDiag15 offDiagonalCoeff
    rw [if_neg (by omega), if_pos ⟨hcop3, hcopN3⟩,
      if_pos ⟨by omega, hmod_eq⟩, if_neg hnot_neg1, hΛ3, hΛN3]
    ring
  · unfold realOffDiag15 offDiagonalCoeff
    rw [if_neg (by omega), if_pos ⟨hcopN3, hcop3⟩,
      if_pos ⟨by omega, hmod_eq.symm⟩, if_neg hnot_neg2, hΛ3, hΛN3]
    ring

/-- Iterated `tsum` of the two-point dominant kernel `domOffDiag15 N`. -/
private lemma tsum_domOffDiag15_eq {N : ℕ} (hw : IsEvenSaturationWitness N) :
    (∑' k : ℕ, ∑' m : ℕ, domOffDiag15 N k m) =
      (2 * Real.log 3 * Real.log ((N + 3 : ℕ) : ℝ)) /
        (((3 : ℝ) ^ 15) * (((N + 3 : ℕ) : ℝ) ^ 15)) := by
  have hN10000 : 10000 ≤ N := hw.2.2.1
  obtain ⟨hv1, hv2⟩ := realOffDiag15_three_pair_eq hw
  have hrow : ∀ k : ℕ, (∑' m : ℕ, domOffDiag15 N k m) =
      if k = 3 then realOffDiag15 N 3 (N + 3)
      else if k = N + 3 then realOffDiag15 N (N + 3) 3
      else 0 := by
    intro k
    by_cases hk3 : k = 3
    · subst hk3
      rw [if_pos rfl, tsum_eq_single (N + 3)]
      · unfold domOffDiag15
        rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
      · intro m hm
        unfold domOffDiag15
        rw [if_neg]
        rintro (⟨_, rfl⟩ | ⟨hEq, _⟩)
        · exact hm rfl
        · omega
    · rw [if_neg hk3]
      by_cases hkN3 : k = N + 3
      · subst hkN3
        rw [if_pos rfl, tsum_eq_single 3]
        · unfold domOffDiag15
          rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
        · intro m hm
          unfold domOffDiag15
          rw [if_neg]
          rintro (⟨hEq, _⟩ | ⟨_, rfl⟩)
          · exact hk3 hEq
          · exact hm rfl
      · rw [if_neg hkN3]
        have h0 : ∀ m : ℕ, domOffDiag15 N k m = 0 := by
          intro m
          unfold domOffDiag15
          rw [if_neg]
          rintro (⟨hEq, _⟩ | ⟨hEq, _⟩)
          · exact hk3 hEq
          · exact hkN3 hEq
        simp_rw [h0, tsum_zero]
  simp_rw [hrow]
  have hpair : ({3, N + 3} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  rw [tsum_eq_sum (s := ({3, N + 3} : Finset ℕ))]
  · rw [Finset.sum_pair (by omega)]
    have hnot : ¬ (N + 3 = 3) := by omega
    rw [if_pos rfl, if_neg hnot, if_pos rfl, hv1, hv2]
    ring
  · intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [if_neg hk.1, if_neg hk.2]

/-- Pointwise bound `remOffDiag15 N k m ≤ U(k, m) + U(m, k)` on an even witness modulus `N`, where
`U = upperTailDiff15 N + upperTailSumHead15 N + upperTailSumMid15 N`. -/
private lemma remOffDiag15_le_symm_upper {N : ℕ} (hw : IsEvenSaturationWitness N) (k m : ℕ) :
    remOffDiag15 N k m ≤
      (upperTailDiff15 N k m + upperTailSumHead15 N k m + upperTailSumMid15 N k m) +
        (upperTailDiff15 N m k + upperTailSumHead15 N m k + upperTailSumMid15 N m k) := by
  rcases hw with ⟨h2N, _hnot3, hN10000, _hpN3, hnpp⟩
  have hnn_d : ∀ a b, 0 ≤ upperTailDiff15 N a b := fun a b => by
    unfold upperTailDiff15; split_ifs
    · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
        (div_nonneg vonMangoldt_nonneg (by positivity))
    · exact le_rfl
  have hnn_sh : ∀ a b, 0 ≤ upperTailSumHead15 N a b := fun a b => by
    unfold upperTailSumHead15; split_ifs
    · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
        (div_nonneg vonMangoldt_nonneg (by positivity))
    · exact le_rfl
  have hnn_sm : ∀ a b, 0 ≤ upperTailSumMid15 N a b := fun a b => by
    unfold upperTailSumMid15; split_ifs
    · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
        (div_nonneg vonMangoldt_nonneg (by positivity))
    · exact le_rfl
  have hRHS_nn :
      0 ≤ (upperTailDiff15 N k m + upperTailSumHead15 N k m + upperTailSumMid15 N k m) +
        (upperTailDiff15 N m k + upperTailSumHead15 N m k + upperTailSumMid15 N m k) := by
    linarith [hnn_d k m, hnn_sh k m, hnn_sm k m, hnn_d m k, hnn_sh m k, hnn_sm m k]
  by_cases hdom : (k = 3 ∧ m = N + 3) ∨ (k = N + 3 ∧ m = 3)
  · unfold remOffDiag15 domOffDiag15
    rw [if_pos hdom, sub_self, abs_zero]
    exact hRHS_nn
  · unfold remOffDiag15 domOffDiag15
    rw [if_neg hdom, sub_zero]
    -- Vanishing cases: `k ≤ 2`, `m ≤ 2`, `¬ (k.Coprime N ∧ m.Coprime N)`, `k = N - 3`, `m = N - 3`, `k = m`.
    by_cases hk2 : k ≤ 2
    · have h0 : realOffDiag15 N k m = 0 := by
        have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk012 with rfl | rfl | rfl
        · simp [realOffDiag15, offDiagonalCoeff]
        · simp [realOffDiag15, offDiagonalCoeff]
        · rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simp [realOffDiag15, offDiagonalCoeff]
          · have hncop : ¬ (Nat.Coprime 2 N ∧ Nat.Coprime m N) := by
              rintro ⟨hc2, _⟩
              have hd2 : 2 ∣ Nat.gcd 2 N := Nat.dvd_gcd dvd_rfl h2N
              rw [hc2.gcd_eq_one] at hd2
              omega
            unfold realOffDiag15 offDiagonalCoeff
            rw [if_neg (by omega), if_neg hncop, zero_div]
      rw [h0, abs_zero]
      exact hRHS_nn
    by_cases hm2 : m ≤ 2
    · have h0 : realOffDiag15 N k m = 0 := by
        have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl
        · simp [realOffDiag15, offDiagonalCoeff]
        · simp [realOffDiag15, offDiagonalCoeff]
        · have hncop : ¬ (Nat.Coprime k N ∧ Nat.Coprime 2 N) := by
            rintro ⟨_, hc2⟩
            have hd2 : 2 ∣ Nat.gcd 2 N := Nat.dvd_gcd dvd_rfl h2N
            rw [hc2.gcd_eq_one] at hd2
            omega
          unfold realOffDiag15 offDiagonalCoeff
          rw [if_neg (by omega), if_neg hncop, zero_div]
      rw [h0, abs_zero]
      exact hRHS_nn
    by_cases hcop : Nat.Coprime k N ∧ Nat.Coprime m N
    · by_cases hkN3 : k = N - 3
      · have hΛ0 : Λ k = 0 := by
          rw [hkN3]
          by_contra hne
          exact hnpp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
        have h0 : realOffDiag15 N k m = 0 := by
          unfold realOffDiag15 offDiagonalCoeff
          rw [if_neg (by omega), if_pos hcop, hΛ0, zero_mul, zero_mul, zero_div]
        rw [h0, abs_zero]
        exact hRHS_nn
      by_cases hmN3 : m = N - 3
      · have hΛ0 : Λ m = 0 := by
          rw [hmN3]
          by_contra hne
          exact hnpp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
        have h0 : realOffDiag15 N k m = 0 := by
          unfold realOffDiag15 offDiagonalCoeff
          rw [if_neg (by omega), if_pos hcop, hΛ0, mul_zero, zero_mul, zero_div]
        rw [h0, abs_zero]
        exact hRHS_nn
      by_cases hkm : k = m
      · subst hkm
        have hnot_neg : ¬ (-((k : ZMod N)) = (k : ZMod N)) := by
          intro hneg
          have hz : ((2 * k : ℕ) : ZMod N) = 0 := by
            push_cast
            have h2k : (2 : ZMod N) * (k : ZMod N) = (k : ZMod N) + (k : ZMod N) := two_mul _
            linear_combination h2k - hneg
          have hdvd : N ∣ 2 * k := (ZMod.natCast_eq_zero_iff (2 * k) N).mp hz
          have hdvd2 : N ∣ 2 := hcop.1.symm.dvd_of_dvd_mul_right hdvd
          have hle2 : N ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
          omega
        have h0 : realOffDiag15 N k k = 0 := by
          unfold realOffDiag15 offDiagonalCoeff
          rw [if_neg (by omega), if_pos hcop, if_neg (fun h => h.1 rfl), if_neg hnot_neg,
            sub_self, mul_zero, zero_div]
        rw [h0, abs_zero]
        exact hRHS_nn
      -- Now `3 ≤ k`, `3 ≤ m`, `k ≠ m`, `k ≠ N - 3`, `m ≠ N - 3`, and `(k, m) ∉ {(3, N+3), (N+3, 3)}`.
      have hk3 : 3 ≤ k := by omega
      have hm3 : 3 ≤ m := by omega
      let wkm : ℝ := (Λ k / (k : ℝ) ^ 15) * (Λ m / (m : ℝ) ^ 15)
      have hwkm_nn : 0 ≤ wkm :=
        mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
          (div_nonneg vonMangoldt_nonneg (by positivity))
      have habs_le :
          |realOffDiag15 N k m| ≤
            wkm * (if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) +
              wkm * (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0) := by
        unfold realOffDiag15 offDiagonalCoeff
        rw [if_neg (by omega), if_pos hcop, abs_div, abs_mul,
          abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg),
          abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) ^ 15) * ((m : ℝ) ^ 15))]
        have htri :
            |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
              (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)| ≤
            (if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) +
              (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        calc
          (Λ k * Λ m *
              |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
                (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)|) /
              ((k : ℝ) ^ 15 * (m : ℝ) ^ 15)
            = wkm *
                |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
                  (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)| := by
                dsimp only [wkm]; ring
          _ ≤ wkm *
                ((if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) +
                  (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)) :=
                mul_le_mul_of_nonneg_left htri hwkm_nn
          _ = _ := mul_add _ _ _
      have hdiff_part :
          wkm * (if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) ≤
            upperTailDiff15 N k m + upperTailDiff15 N m k := by
        by_cases hd : k ≠ m ∧ (k : ZMod N) = (m : ZMod N)
        · rw [if_pos hd, mul_one]
          rcases lt_or_gt_of_ne hd.1 with hlt | hgt
          · have hdvd : N ∣ m - k := by
              have hz : ((m - k : ℕ) : ZMod N) = 0 := by
                have hc : (m : ZMod N) = ((m - k : ℕ) : ZMod N) + (k : ZMod N) := by
                  conv_lhs => rw [(Nat.sub_add_cancel hlt.le).symm]
                  push_cast; rfl
                linear_combination hc.symm + hd.2.symm
              exact (ZMod.natCast_eq_zero_iff (m - k) N).mp hz
            have hval : upperTailDiff15 N k m = wkm := by
              unfold upperTailDiff15
              rw [if_pos ⟨hk3, hlt, fun h => hdom (Or.inl h), hdvd⟩]
            linarith [hval, hnn_d m k]
          · have hdvd : N ∣ k - m := by
              have hz : ((k - m : ℕ) : ZMod N) = 0 := by
                have hc : (k : ZMod N) = ((k - m : ℕ) : ZMod N) + (m : ZMod N) := by
                  conv_lhs => rw [(Nat.sub_add_cancel hgt.le).symm]
                  push_cast; rfl
                linear_combination hc.symm + hd.2
              exact (ZMod.natCast_eq_zero_iff (k - m) N).mp hz
            have hval : upperTailDiff15 N m k = wkm := by
              unfold upperTailDiff15
              rw [if_pos ⟨hm3, hgt, fun h => hdom (Or.inr ⟨h.2, h.1⟩), hdvd⟩]
              dsimp only [wkm]; ring
            linarith [hval, hnn_d k m]
        · rw [if_neg hd, mul_zero]
          linarith [hnn_d k m, hnn_d m k]
      have hsum_part :
          wkm * (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0) ≤
            (upperTailSumHead15 N k m + upperTailSumMid15 N k m) +
              (upperTailSumHead15 N m k + upperTailSumMid15 N m k) := by
        by_cases hs : -((k : ZMod N)) = (m : ZMod N)
        · rw [if_pos hs, mul_one]
          have hdvd : N ∣ k + m := by
            have hz : ((k + m : ℕ) : ZMod N) = 0 := by
              push_cast; linear_combination -hs
            exact (ZMod.natCast_eq_zero_iff (k + m) N).mp hz
          rcases lt_or_gt_of_ne hkm with hlt | hgt
          · by_cases h6 : 6 * k ≤ k + m
            · have hval : upperTailSumHead15 N k m = wkm := by
                unfold upperTailSumHead15
                rw [if_pos ⟨hk3, hlt, hmN3, hdvd, h6⟩]
              linarith [hval, hnn_sm k m, hnn_sh m k, hnn_sm m k]
            · have hval : upperTailSumMid15 N k m = wkm := by
                unfold upperTailSumMid15
                rw [if_pos ⟨hk3, hlt, hdvd, by omega⟩]
              linarith [hval, hnn_sh k m, hnn_sh m k, hnn_sm m k]
          · have hdvd' : N ∣ m + k := by rwa [add_comm]
            by_cases h6 : 6 * m ≤ m + k
            · have hval : upperTailSumHead15 N m k = wkm := by
                unfold upperTailSumHead15
                rw [if_pos ⟨hm3, hgt, hkN3, hdvd', h6⟩]
                dsimp only [wkm]; ring
              linarith [hval, hnn_sh k m, hnn_sm k m, hnn_sm m k]
            · have hval : upperTailSumMid15 N m k = wkm := by
                unfold upperTailSumMid15
                rw [if_pos ⟨hm3, hgt, hdvd', by omega⟩]
                dsimp only [wkm]; ring
              linarith [hval, hnn_sh k m, hnn_sm k m, hnn_sh m k]
        · rw [if_neg hs, mul_zero]
          linarith [hnn_sh k m, hnn_sm k m, hnn_sh m k, hnn_sm m k]
      linarith [habs_le, hdiff_part, hsum_part]
    · have h0 : realOffDiag15 N k m = 0 := by
        unfold realOffDiag15 offDiagonalCoeff
        rw [if_neg (by omega), if_neg hcop, zero_div]
      rw [h0, abs_zero]
      exact hRHS_nn

/-- Tail bound `∑'_{q ≥ 2} 1 / q^14 ≤ 1 / 16000` obtained by pulling out `q = 2, 3` and applying
`summable_and_tsum_inv_pow14_ge_le` at `K = 4`. -/
private lemma tsum_inv_pow14_ge_two_le :
    (∑' q : ℕ, if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) ≤ (1 / 16000 : ℝ) := by
  obtain ⟨hsum2, _⟩ := summable_and_tsum_inv_pow14_ge_le (K := 2) (by norm_num)
  obtain ⟨hsum4, hle4⟩ := summable_and_tsum_inv_pow14_ge_le (K := 4) (by norm_num)
  have hsplit :
      (fun q : ℕ => if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) =
        (fun q : ℕ =>
          (if q = 2 then (1 : ℝ) / ((2 : ℝ) ^ 14) else 0) +
          (if q = 3 then (1 : ℝ) / ((3 : ℝ) ^ 14) else 0) +
          (if 4 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)) := by
    ext q
    by_cases hq2 : q = 2
    · subst hq2; norm_num
    by_cases hq3 : q = 3
    · subst hq3; norm_num
    by_cases hq4 : 4 ≤ q
    · have h2 : 2 ≤ q := by omega
      rw [if_pos h2, if_neg hq2, if_neg hq3, if_pos hq4]; ring
    · have hn2 : ¬ (2 ≤ q) := by omega
      rw [if_neg hn2, if_neg hq2, if_neg hq3, if_neg hq4]; ring
  have hs_eq2 : Summable (fun q : ℕ => if q = 2 then (1 : ℝ) / ((2 : ℝ) ^ 14) else 0) :=
    (hasSum_ite_eq (2 : ℕ) ((1 : ℝ) / ((2 : ℝ) ^ 14))).summable
  have hs_eq3 : Summable (fun q : ℕ => if q = 3 then (1 : ℝ) / ((3 : ℝ) ^ 14) else 0) :=
    (hasSum_ite_eq (3 : ℕ) ((1 : ℝ) / ((3 : ℝ) ^ 14))).summable
  rw [hsplit, Summable.tsum_add (hs_eq2.add hs_eq3) hsum4,
    Summable.tsum_add hs_eq2 hs_eq3, tsum_ite_eq, tsum_ite_eq]
  have h4_num : (1 : ℝ) / (((4 - 1 : ℕ) : ℝ) ^ 13) = (1 : ℝ) / ((3 : ℝ) ^ 13) := by norm_num
  rw [h4_num] at hle4
  linarith [hle4, show (1 : ℝ) / ((2 : ℝ) ^ 14) + (1 : ℝ) / ((3 : ℝ) ^ 14) +
      (1 : ℝ) / ((3 : ℝ) ^ 13) ≤ (1 / 16000 : ℝ) by norm_num]

/-- Full `q ≥ 1` series bound `∑'_{q ≥ 1} 1 / q^14 ≤ 2`. -/
private lemma tsum_inv_pow14_ge_one_le :
    (∑' q : ℕ, if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) ≤ 2 := by
  obtain ⟨hsum2, hle2⟩ := summable_and_tsum_inv_pow14_ge_le (K := 2) (by norm_num)
  have hsplit :
      (fun q : ℕ => if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) =
        (fun q : ℕ =>
          (if q = 1 then (1 : ℝ) else 0) +
          (if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)) := by
    ext q
    by_cases hq1 : q = 1
    · subst hq1; norm_num
    by_cases hq2 : 2 ≤ q
    · have h1 : 1 ≤ q := by omega
      rw [if_pos h1, if_neg hq1, if_pos hq2]; ring
    · have hn1 : ¬ (1 ≤ q) := by omega
      rw [if_neg hn1, if_neg hq1, if_neg hq2]; ring
  have hs_eq1 : Summable (fun q : ℕ => if q = 1 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).summable
  rw [hsplit, Summable.tsum_add hs_eq1 hsum2, tsum_ite_eq]
  have h2_num : (1 : ℝ) / (((2 - 1 : ℕ) : ℝ) ^ 13) = 1 := by norm_num
  rw [h2_num] at hle2
  linarith only [hle2]

/-- Row sum bound for `upperTailDiff15 N a`: for `a = 3`, `q ≥ 2` forces weight `≤ 1 / 16000`;
for `a ≥ 4`, `q ≥ 1` forces weight `≤ 2` (and `a = 4` vanishes on even `N`, or is bounded directly
since `∑_{a ≥ 4} 1 / a^14 ≤ 1 / 3^13`? Note: on even `N`, `a = 4` is even; to avoid needing oddness
of `a` inside `upperTailDiff15`, we keep `a = 4` separate or pull out `a = 4`: even simpler, pull
out `Λ 4 = log 2`? Wait: `Λ 4 ≠ 0`, so we SHOULD exclude even `a` in `upperTailDiff15` and
`upperTailSumHead15` so `a ≥ 5`!). -/
private def upperTailOddDiff15 (N a b : ℕ) : ℝ :=
  if 3 ≤ a ∧ ¬ (2 ∣ a) ∧ a < b ∧ ¬ (a = 3 ∧ b = N + 3) ∧ N ∣ b - a then
    (Λ a / (a : ℝ) ^ 15) * (Λ b / (b : ℝ) ^ 15)
  else 0

private def upperTailOddSumHead15 (N a b : ℕ) : ℝ :=
  if 3 ≤ a ∧ ¬ (2 ∣ a) ∧ a < b ∧ b ≠ N - 3 ∧ N ∣ a + b ∧ 6 * a ≤ a + b then
    (Λ a / (a : ℝ) ^ 15) * (Λ b / (b : ℝ) ^ 15)
  else 0

/-- Refined symmetric upper-triangular bound retaining `¬ (2 ∣ a)` from `Coprime a N` on even `N`. -/
private lemma remOffDiag15_le_symm_odd_upper {N : ℕ} (hw : IsEvenSaturationWitness N) (k m : ℕ) :
    remOffDiag15 N k m ≤
      (upperTailOddDiff15 N k m + upperTailOddSumHead15 N k m + upperTailSumMid15 N k m) +
        (upperTailOddDiff15 N m k + upperTailOddSumHead15 N m k + upperTailSumMid15 N m k) := by
  have h2N : 2 ∣ N := hw.1
  have hodd_of_cop : ∀ x : ℕ, Nat.Coprime x N → ¬ (2 ∣ x) := by
    intro x hcx h2x
    have hd : 2 ∣ Nat.gcd x N := Nat.dvd_gcd h2x h2N
    rw [hcx.gcd_eq_one] at hd
    omega
  by_cases hcop : Nat.Coprime k N ∧ Nat.Coprime m N
  · have hok : ¬ (2 ∣ k) := hodd_of_cop k hcop.1
    have hom : ¬ (2 ∣ m) := hodd_of_cop m hcop.2
    have h1 : upperTailDiff15 N k m = upperTailOddDiff15 N k m := by
      unfold upperTailDiff15 upperTailOddDiff15
      by_cases hc : 3 ≤ k ∧ k < m ∧ ¬ (k = 3 ∧ m = N + 3) ∧ N ∣ m - k
      · rw [if_pos hc, if_pos ⟨hc.1, hok, hc.2.1, hc.2.2.1, hc.2.2.2⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
    have h2 : upperTailDiff15 N m k = upperTailOddDiff15 N m k := by
      unfold upperTailDiff15 upperTailOddDiff15
      by_cases hc : 3 ≤ m ∧ m < k ∧ ¬ (m = 3 ∧ k = N + 3) ∧ N ∣ k - m
      · rw [if_pos hc, if_pos ⟨hc.1, hom, hc.2.1, hc.2.2.1, hc.2.2.2⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
    have h3 : upperTailSumHead15 N k m = upperTailOddSumHead15 N k m := by
      unfold upperTailSumHead15 upperTailOddSumHead15
      by_cases hc : 3 ≤ k ∧ k < m ∧ m ≠ N - 3 ∧ N ∣ k + m ∧ 6 * k ≤ k + m
      · rw [if_pos hc, if_pos ⟨hc.1, hok, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]
    have h4 : upperTailSumHead15 N m k = upperTailOddSumHead15 N m k := by
      unfold upperTailSumHead15 upperTailOddSumHead15
      by_cases hc : 3 ≤ m ∧ m < k ∧ k ≠ N - 3 ∧ N ∣ m + k ∧ 6 * m ≤ m + k
      · rw [if_pos hc, if_pos ⟨hc.1, hom, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)]
    have hbase := remOffDiag15_le_symm_upper hw k m
    rwa [h1, h2, h3, h4] at hbase
  · -- When `¬ (k.Coprime N ∧ m.Coprime N)`, `realOffDiag15 N k m = 0` and `domOffDiag15 N k m = 0`.
    have h0 : remOffDiag15 N k m = 0 := by
      have hreal0 : realOffDiag15 N k m = 0 := by
        unfold realOffDiag15 offDiagonalCoeff
        by_cases hkm0 : k = 0 ∨ m = 0
        · rw [if_pos hkm0, zero_div]
        · rw [if_neg hkm0, if_neg hcop, zero_div]
      unfold remOffDiag15 domOffDiag15
      split_ifs <;> simp [hreal0]
    rw [h0]
    have hnn_od : ∀ a b, 0 ≤ upperTailOddDiff15 N a b := fun a b => by
      unfold upperTailOddDiff15; split_ifs
      · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
          (div_nonneg vonMangoldt_nonneg (by positivity))
      · exact le_rfl
    have hnn_osh : ∀ a b, 0 ≤ upperTailOddSumHead15 N a b := fun a b => by
      unfold upperTailOddSumHead15; split_ifs
      · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
          (div_nonneg vonMangoldt_nonneg (by positivity))
      · exact le_rfl
    have hnn_sm : ∀ a b, 0 ≤ upperTailSumMid15 N a b := fun a b => by
      unfold upperTailSumMid15; split_ifs
      · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
          (div_nonneg vonMangoldt_nonneg (by positivity))
      · exact le_rfl
    linarith [hnn_od k m, hnn_osh k m, hnn_sm k m, hnn_od m k, hnn_osh m k, hnn_sm m k]

/-- Row sum bound for `upperTailOddDiff15 N a`. -/
private lemma tsum_upperTailOddDiff15_row_le {N : ℕ} (hN : 10000 ≤ N) (a : ℕ) :
    (∑' b : ℕ, upperTailOddDiff15 N a b) ≤
      ((5 / 4 : ℝ) ^ 15) * (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15)) *
        (if a = 3 then (1 / 16000 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15))
         else if a = 5 then 2 * (2 / ((5 : ℝ) ^ 15))
         else if 7 ≤ a then 2 * ((1 : ℝ) / ((a : ℝ) ^ 14))
         else 0) := by
  let L_N : ℝ := ((5 / 4 : ℝ) ^ 15) * (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15))
  have hLN_nn : 0 ≤ L_N := by
    dsimp only [L_N]
    have hlog : 0 ≤ Real.log ((N + 3 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 3 by omega))
    positivity
  by_cases ha_valid : 3 ≤ a ∧ ¬ (2 ∣ a)
  · by_cases ha3 : a = 3
    · subst ha3
      rw [if_pos rfl]
      obtain ⟨hsum_q2, _⟩ := summable_and_tsum_inv_pow14_ge_le (K := 2) (by norm_num)
      let G (q : ℕ) : ℝ :=
        L_N * (Real.log 3 / ((3 : ℝ) ^ 15)) * (if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
      have hG_sum : Summable G := hsum_q2.mul_left _
      let S : Set ℕ := {b : ℕ | 3 < b ∧ b ≠ N + 3 ∧ N ∣ b - 3}
      have hsupp : Function.support (upperTailOddDiff15 N 3) ⊆ S := by
        intro b hb
        by_contra hnot
        apply hb
        unfold upperTailOddDiff15
        rw [if_neg]
        rintro ⟨_, _, hlt, hne, hdvd⟩
        exact hnot ⟨hlt, fun h => hne ⟨rfl, h⟩, hdvd⟩
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let f (r : S) : ℕ := (r.1 - 3) / N
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ hfeq
        apply Subtype.ext
        have h1 := Nat.div_mul_cancel r₁.2.2.2
        have h2 := Nat.div_mul_cancel r₂.2.2.2
        have hsub : r₁.1 - 3 = r₂.1 - 3 := by
          calc
            r₁.1 - 3 = f r₁ * N := h1.symm
            _ = f r₂ * N := by rw [hfeq]
            _ = r₂.1 - 3 := h2
        have hle1 : 3 ≤ r₁.1 := r₁.2.1.le
        have hle2 : 3 ≤ r₂.1 := r₂.2.1.le
        omega
      have hb_le : ∀ r : S, upperTailOddDiff15 N 3 r.1 ≤ G (f r) := by
        intro r
        rcases r.2 with ⟨hlt, hne, hdvd⟩
        have hmul : f r * N = r.1 - 3 := Nat.div_mul_cancel hdvd
        have hfq2 : 2 ≤ f r := by
          by_contra hlt2
          have h01 : f r = 0 ∨ f r = 1 := by omega
          rcases h01 with h0 | h1
          · rw [h0, zero_mul] at hmul; omega
          · rw [h1, one_mul] at hmul; exact hne (by omega)
        have h5b : 4 * f r * (N + 3) ≤ 5 * r.1 := by
          have hr_eq : r.1 = f r * N + 3 := by omega
          rw [hr_eq]
          nlinarith only [hN, hfq2]
        have hm_bd := mangoldt_div_pow15_le_of_four_fifths_le hN (by omega : 1 ≤ f r) h5b
        have hΛ3 : Λ 3 = Real.log 3 := by
          rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]; norm_num
        unfold upperTailOddDiff15
        rw [if_pos ⟨le_rfl, by omega, hlt, fun h => hne h.2, hdvd⟩, hΛ3]
        dsimp only [G, L_N]
        rw [if_pos hfq2]
        have h3_nn : 0 ≤ Real.log 3 / ((3 : ℝ) ^ 15) :=
          div_nonneg (zero_le_one.trans one_lt_log_three.le) (by positivity)
        calc
          (Real.log 3 / (3 : ℝ) ^ 15) * (Λ r.1 / (r.1 : ℝ) ^ 15)
            ≤ (Real.log 3 / (3 : ℝ) ^ 15) *
                (((5 / 4 : ℝ) ^ 15) * ((1 : ℝ) / ((f r : ℝ) ^ 14)) *
                  (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15))) :=
              mul_le_mul_of_nonneg_left hm_bd h3_nn
          _ = _ := by ring
      have hr_sum : Summable (fun r : S => upperTailOddDiff15 N 3 r.1) :=
        (hG_sum.comp_injective hf_inj).of_nonneg_of_le
          (fun r => by
            unfold upperTailOddDiff15; split_ifs
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
                (div_nonneg vonMangoldt_nonneg (by positivity))
            · exact le_rfl)
          hb_le
      have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
        dsimp only [G]
        have h3_nn : 0 ≤ Real.log 3 / ((3 : ℝ) ^ 15) :=
          div_nonneg (zero_le_one.trans one_lt_log_three.le) (by positivity)
        split_ifs <;> positivity
      have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
      refine hle.trans ?_
      dsimp only [G]
      rw [tsum_mul_left]
      have h3_nn : 0 ≤ L_N * (Real.log 3 / ((3 : ℝ) ^ 15)) :=
        mul_nonneg hLN_nn (div_nonneg (zero_le_one.trans one_lt_log_three.le) (by positivity))
      calc
        L_N * (Real.log 3 / (3 : ℝ) ^ 15) *
            (∑' q : ℕ, if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
          ≤ L_N * (Real.log 3 / (3 : ℝ) ^ 15) * (1 / 16000 : ℝ) :=
            mul_le_mul_of_nonneg_left tsum_inv_pow14_ge_two_le h3_nn
        _ = L_N * ((1 / 16000 : ℝ) * (Real.log 3 / (3 : ℝ) ^ 15)) := by ring
    · have ha5 : 5 ≤ a := by
        have hne4 : a ≠ 4 := fun h4 => ha_valid.2 ⟨2, by omega⟩
        omega
      let aCoeff : ℝ := if a = 5 then 2 / ((5 : ℝ) ^ 15) else (1 : ℝ) / ((a : ℝ) ^ 14)
      have haCoeff_nn : 0 ≤ aCoeff := by dsimp only [aCoeff]; split_ifs <;> positivity
      have hrhs_eq :
          (if a = 3 then (1 / 16000 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15))
           else if a = 5 then 2 * (2 / ((5 : ℝ) ^ 15))
           else if 7 ≤ a then 2 * ((1 : ℝ) / ((a : ℝ) ^ 14))
           else 0) = 2 * aCoeff := by
        rw [if_neg ha3]
        by_cases h5 : a = 5
        · dsimp only [aCoeff]; rw [if_pos h5, if_pos h5]
        · have hne6 : a ≠ 6 := fun h6 => ha_valid.2 ⟨3, by omega⟩
          have ha7 : 7 ≤ a := by omega
          dsimp only [aCoeff]; rw [if_neg h5, if_neg h5, if_pos ha7]
      rw [hrhs_eq]
      obtain ⟨hsum_q2, _⟩ := summable_and_tsum_inv_pow14_ge_le (K := 2) (by norm_num)
      have hsum_q1 : Summable (fun q : ℕ => if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) := by
        have hcongr : (fun q : ℕ => if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) =
            fun q : ℕ => (if q = 1 then (1 : ℝ) else 0) +
              (if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) := by
          ext q
          by_cases h1 : q = 1
          · subst h1; norm_num
          by_cases h2 : 2 ≤ q
          · rw [if_pos (by omega), if_neg h1, if_pos h2]; ring
          · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
        rw [hcongr]
        exact (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).summable.add hsum_q2
      let G (q : ℕ) : ℝ :=
        L_N * aCoeff * (if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
      have hG_sum : Summable G := hsum_q1.mul_left _
      let S : Set ℕ := {b : ℕ | a < b ∧ N ∣ b - a}
      have hsupp : Function.support (upperTailOddDiff15 N a) ⊆ S := by
        intro b hb
        by_contra hnot
        apply hb
        unfold upperTailOddDiff15
        rw [if_neg]
        rintro ⟨_, _, hlt, _, hdvd⟩
        exact hnot ⟨hlt, hdvd⟩
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let f (r : S) : ℕ := (r.1 - a) / N
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ hfeq
        apply Subtype.ext
        have h1 := Nat.div_mul_cancel r₁.2.2
        have h2 := Nat.div_mul_cancel r₂.2.2
        have hsub : r₁.1 - a = r₂.1 - a := by
          calc
            r₁.1 - a = f r₁ * N := h1.symm
            _ = f r₂ * N := by rw [hfeq]
            _ = r₂.1 - a := h2
        have hle1 : a ≤ r₁.1 := r₁.2.1.le
        have hle2 : a ≤ r₂.1 := r₂.2.1.le
        omega
      have ha_term_le : Λ a / (a : ℝ) ^ 15 ≤ aCoeff := by
        dsimp only [aCoeff]
        by_cases h5 : a = 5
        · subst h5
          rw [if_pos rfl, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_five]
          exact div_le_div_of_nonneg_right (by simpa using log_five_lt_two.le) (by positivity)
        · rw [if_neg h5]
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
          have hlog : Λ a ≤ (a : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos ha_pos
            linarith [vonMangoldt_le_log (n := a)]
          calc
            Λ a / (a : ℝ) ^ 15 ≤ (a : ℝ) / (a : ℝ) ^ 15 :=
              div_le_div_of_nonneg_right hlog (by positivity)
            _ = (1 : ℝ) / ((a : ℝ) ^ 14) := by
              rw [show (15 : ℕ) = 14 + 1 by rfl, pow_succ]
              field_simp [ha_pos.ne']
      have hb_le : ∀ r : S, upperTailOddDiff15 N a r.1 ≤ G (f r) := by
        intro r
        rcases r.2 with ⟨hlt, hdvd⟩
        have hmul : f r * N = r.1 - a := Nat.div_mul_cancel hdvd
        have hfq1 : 1 ≤ f r := by
          by_contra h0
          have hf0 : f r = 0 := by omega
          rw [hf0, zero_mul] at hmul; omega
        have h5b : 4 * f r * (N + 3) ≤ 5 * r.1 := by
          have hr_eq : r.1 = f r * N + a := by omega
          rw [hr_eq]
          nlinarith only [hN, hfq1, ha5]
        have hm_bd := mangoldt_div_pow15_le_of_four_fifths_le hN hfq1 h5b
        unfold upperTailOddDiff15
        rw [if_pos ⟨ha_valid.1, ha_valid.2, hlt, fun h => ha3 h.1, hdvd⟩]
        dsimp only [G, L_N]
        rw [if_pos hfq1]
        have hm_nn : 0 ≤ Λ r.1 / (r.1 : ℝ) ^ 15 :=
          div_nonneg vonMangoldt_nonneg (by positivity)
        calc
          (Λ a / (a : ℝ) ^ 15) * (Λ r.1 / (r.1 : ℝ) ^ 15)
            ≤ aCoeff *
                (((5 / 4 : ℝ) ^ 15) * ((1 : ℝ) / ((f r : ℝ) ^ 14)) *
                  (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15))) :=
              mul_le_mul ha_term_le hm_bd hm_nn haCoeff_nn
          _ = _ := by ring
      have hr_sum : Summable (fun r : S => upperTailOddDiff15 N a r.1) :=
        (hG_sum.comp_injective hf_inj).of_nonneg_of_le
          (fun r => by
            unfold upperTailOddDiff15; split_ifs
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
                (div_nonneg vonMangoldt_nonneg (by positivity))
            · exact le_rfl)
          hb_le
      have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
        dsimp only [G]; split_ifs <;> positivity
      have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
      refine hle.trans ?_
      dsimp only [G]
      rw [tsum_mul_left]
      calc
        L_N * aCoeff *
            (∑' q : ℕ, if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
          ≤ L_N * aCoeff * 2 :=
            mul_le_mul_of_nonneg_left tsum_inv_pow14_ge_one_le (mul_nonneg hLN_nn haCoeff_nn)
        _ = L_N * (2 * aCoeff) := by ring
  · have hzero : (∑' b : ℕ, upperTailOddDiff15 N a b) = 0 := by
      have h0 : ∀ b : ℕ, upperTailOddDiff15 N a b = 0 := by
        intro b
        unfold upperTailOddDiff15
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        exact ha_valid ⟨h1, h2⟩
      simp_rw [h0, tsum_zero]
    rw [hzero]
    split_ifs <;> positivity

/-- Row sum bound for `upperTailOddSumHead15 N a`. -/
private lemma tsum_upperTailOddSumHead15_row_le {N : ℕ} (hN : 10000 ≤ N) (a : ℕ) :
    (∑' b : ℕ, upperTailOddSumHead15 N a b) ≤
      ((5 / 4 : ℝ) ^ 15) * (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15)) *
        (if a = 3 then (1 / 16000 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15))
         else if a = 5 then 2 * (2 / ((5 : ℝ) ^ 15))
         else if 7 ≤ a then 2 * ((1 : ℝ) / ((a : ℝ) ^ 14))
         else 0) := by
  let L_N : ℝ := ((5 / 4 : ℝ) ^ 15) * (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15))
  have hLN_nn : 0 ≤ L_N := by
    dsimp only [L_N]
    have hlog : 0 ≤ Real.log ((N + 3 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 3 by omega))
    positivity
  by_cases ha_valid : 3 ≤ a ∧ ¬ (2 ∣ a)
  · by_cases ha3 : a = 3
    · subst ha3
      rw [if_pos rfl]
      obtain ⟨hsum_q2, _⟩ := summable_and_tsum_inv_pow14_ge_le (K := 2) (by norm_num)
      let G (q : ℕ) : ℝ :=
        L_N * (Real.log 3 / ((3 : ℝ) ^ 15)) * (if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
      have hG_sum : Summable G := hsum_q2.mul_left _
      let S : Set ℕ := {b : ℕ | 3 < b ∧ b ≠ N - 3 ∧ N ∣ 3 + b ∧ 18 ≤ 3 + b}
      have hsupp : Function.support (upperTailOddSumHead15 N 3) ⊆ S := by
        intro b hb
        by_contra hnot
        apply hb
        unfold upperTailOddSumHead15
        rw [if_neg]
        rintro ⟨_, _, hlt, hne, hdvd, h6⟩
        exact hnot ⟨hlt, hne, hdvd, by omega⟩
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let f (r : S) : ℕ := (3 + r.1) / N
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ hfeq
        apply Subtype.ext
        have h1 := Nat.div_mul_cancel r₁.2.2.2.1
        have h2 := Nat.div_mul_cancel r₂.2.2.2.1
        have hadd : 3 + r₁.1 = 3 + r₂.1 := by
          calc
            3 + r₁.1 = f r₁ * N := h1.symm
            _ = f r₂ * N := by rw [hfeq]
            _ = 3 + r₂.1 := h2
        omega
      have hb_le : ∀ r : S, upperTailOddSumHead15 N 3 r.1 ≤ G (f r) := by
        intro r
        rcases r.2 with ⟨hlt, hne, hdvd, h18⟩
        have hmul : f r * N = 3 + r.1 := Nat.div_mul_cancel hdvd
        have hfq2 : 2 ≤ f r := by
          by_contra hlt2
          have h01 : f r = 0 ∨ f r = 1 := by omega
          rcases h01 with h0 | h1
          · rw [h0, zero_mul] at hmul; omega
          · rw [h1, one_mul] at hmul; exact hne (by omega)
        have h5b : 4 * f r * (N + 3) ≤ 5 * r.1 := by
          have hr_eq : r.1 = f r * N - 3 := by omega
          have hmul_ge : 20000 ≤ f r * N := by nlinarith only [hN, hfq2]
          zify [show 3 ≤ f r * N by omega] at hr_eq ⊢
          rw [hr_eq]
          nlinarith only [hN, hfq2]
        have hm_bd := mangoldt_div_pow15_le_of_four_fifths_le hN (by omega : 1 ≤ f r) h5b
        have hΛ3 : Λ 3 = Real.log 3 := by
          rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]; norm_num
        unfold upperTailOddSumHead15
        rw [if_pos ⟨le_rfl, by omega, hlt, hne, hdvd, by omega⟩, hΛ3]
        dsimp only [G, L_N]
        rw [if_pos hfq2]
        have h3_nn : 0 ≤ Real.log 3 / ((3 : ℝ) ^ 15) :=
          div_nonneg (zero_le_one.trans one_lt_log_three.le) (by positivity)
        calc
          (Real.log 3 / (3 : ℝ) ^ 15) * (Λ r.1 / (r.1 : ℝ) ^ 15)
            ≤ (Real.log 3 / (3 : ℝ) ^ 15) *
                (((5 / 4 : ℝ) ^ 15) * ((1 : ℝ) / ((f r : ℝ) ^ 14)) *
                  (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15))) :=
              mul_le_mul_of_nonneg_left hm_bd h3_nn
          _ = _ := by ring
      have hr_sum : Summable (fun r : S => upperTailOddSumHead15 N 3 r.1) :=
        (hG_sum.comp_injective hf_inj).of_nonneg_of_le
          (fun r => by
            unfold upperTailOddSumHead15; split_ifs
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
                (div_nonneg vonMangoldt_nonneg (by positivity))
            · exact le_rfl)
          hb_le
      have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
        dsimp only [G]
        have h3_nn : 0 ≤ Real.log 3 / ((3 : ℝ) ^ 15) :=
          div_nonneg (zero_le_one.trans one_lt_log_three.le) (by positivity)
        split_ifs <;> positivity
      have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
      refine hle.trans ?_
      dsimp only [G]
      rw [tsum_mul_left]
      have h3_nn : 0 ≤ L_N * (Real.log 3 / ((3 : ℝ) ^ 15)) :=
        mul_nonneg hLN_nn (div_nonneg (zero_le_one.trans one_lt_log_three.le) (by positivity))
      calc
        L_N * (Real.log 3 / (3 : ℝ) ^ 15) *
            (∑' q : ℕ, if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
          ≤ L_N * (Real.log 3 / (3 : ℝ) ^ 15) * (1 / 16000 : ℝ) :=
            mul_le_mul_of_nonneg_left tsum_inv_pow14_ge_two_le h3_nn
        _ = L_N * ((1 / 16000 : ℝ) * (Real.log 3 / (3 : ℝ) ^ 15)) := by ring
    · have ha5 : 5 ≤ a := by
        have hne4 : a ≠ 4 := fun h4 => ha_valid.2 ⟨2, by omega⟩
        omega
      let aCoeff : ℝ := if a = 5 then 2 / ((5 : ℝ) ^ 15) else (1 : ℝ) / ((a : ℝ) ^ 14)
      have haCoeff_nn : 0 ≤ aCoeff := by dsimp only [aCoeff]; split_ifs <;> positivity
      have hrhs_eq :
          (if a = 3 then (1 / 16000 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15))
           else if a = 5 then 2 * (2 / ((5 : ℝ) ^ 15))
           else if 7 ≤ a then 2 * ((1 : ℝ) / ((a : ℝ) ^ 14))
           else 0) = 2 * aCoeff := by
        rw [if_neg ha3]
        by_cases h5 : a = 5
        · dsimp only [aCoeff]; rw [if_pos h5, if_pos h5]
        · have hne6 : a ≠ 6 := fun h6 => ha_valid.2 ⟨3, by omega⟩
          have ha7 : 7 ≤ a := by omega
          dsimp only [aCoeff]; rw [if_neg h5, if_neg h5, if_pos ha7]
      rw [hrhs_eq]
      obtain ⟨hsum_q2, _⟩ := summable_and_tsum_inv_pow14_ge_le (K := 2) (by norm_num)
      have hsum_q1 : Summable (fun q : ℕ => if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) := by
        have hcongr : (fun q : ℕ => if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) =
            fun q : ℕ => (if q = 1 then (1 : ℝ) else 0) +
              (if 2 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0) := by
          ext q
          by_cases h1 : q = 1
          · subst h1; norm_num
          by_cases h2 : 2 ≤ q
          · rw [if_pos (by omega), if_neg h1, if_pos h2]; ring
          · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
        rw [hcongr]
        exact (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).summable.add hsum_q2
      let G (q : ℕ) : ℝ :=
        L_N * aCoeff * (if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
      have hG_sum : Summable G := hsum_q1.mul_left _
      let S : Set ℕ := {b : ℕ | a < b ∧ b ≠ N - 3 ∧ N ∣ a + b ∧ 6 * a ≤ a + b}
      have hsupp : Function.support (upperTailOddSumHead15 N a) ⊆ S := by
        intro b hb
        by_contra hnot
        apply hb
        unfold upperTailOddSumHead15
        rw [if_neg]
        rintro ⟨_, _, hlt, hne, hdvd, h6⟩
        exact hnot ⟨hlt, hne, hdvd, h6⟩
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let f (r : S) : ℕ := (a + r.1) / N
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ hfeq
        apply Subtype.ext
        have h1 := Nat.div_mul_cancel r₁.2.2.2.1
        have h2 := Nat.div_mul_cancel r₂.2.2.2.1
        have hadd : a + r₁.1 = a + r₂.1 := by
          calc
            a + r₁.1 = f r₁ * N := h1.symm
            _ = f r₂ * N := by rw [hfeq]
            _ = a + r₂.1 := h2
        omega
      have ha_term_le : Λ a / (a : ℝ) ^ 15 ≤ aCoeff := by
        dsimp only [aCoeff]
        by_cases h5 : a = 5
        · subst h5
          rw [if_pos rfl, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_five]
          exact div_le_div_of_nonneg_right (by simpa using log_five_lt_two.le) (by positivity)
        · rw [if_neg h5]
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
          have hlog : Λ a ≤ (a : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos ha_pos
            linarith [vonMangoldt_le_log (n := a)]
          calc
            Λ a / (a : ℝ) ^ 15 ≤ (a : ℝ) / (a : ℝ) ^ 15 :=
              div_le_div_of_nonneg_right hlog (by positivity)
            _ = (1 : ℝ) / ((a : ℝ) ^ 14) := by
              rw [show (15 : ℕ) = 14 + 1 by rfl, pow_succ]
              field_simp [ha_pos.ne']
      have hb_le : ∀ r : S, upperTailOddSumHead15 N a r.1 ≤ G (f r) := by
        intro r
        rcases r.2 with ⟨hlt, hne, hdvd, h6⟩
        have hmul : f r * N = a + r.1 := Nat.div_mul_cancel hdvd
        have hfq1 : 1 ≤ f r := by
          by_contra h0
          have hf0 : f r = 0 := by omega
          rw [hf0, zero_mul] at hmul; omega
        have h5b : 4 * f r * (N + 3) ≤ 5 * r.1 := by
          have h6r : 5 * (f r * N) ≤ 6 * r.1 := by omega
          have h24 : 24 * (f r * (N + 3)) ≤ 25 * (f r * N) := by nlinarith only [hN, hfq1]
          linarith only [h6r, h24]
        have hm_bd := mangoldt_div_pow15_le_of_four_fifths_le hN hfq1 h5b
        unfold upperTailOddSumHead15
        rw [if_pos ⟨ha_valid.1, ha_valid.2, hlt, hne, hdvd, h6⟩]
        dsimp only [G, L_N]
        rw [if_pos hfq1]
        have hm_nn : 0 ≤ Λ r.1 / (r.1 : ℝ) ^ 15 :=
          div_nonneg vonMangoldt_nonneg (by positivity)
        calc
          (Λ a / (a : ℝ) ^ 15) * (Λ r.1 / (r.1 : ℝ) ^ 15)
            ≤ aCoeff *
                (((5 / 4 : ℝ) ^ 15) * ((1 : ℝ) / ((f r : ℝ) ^ 14)) *
                  (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15))) :=
              mul_le_mul ha_term_le hm_bd hm_nn haCoeff_nn
          _ = _ := by ring
      have hr_sum : Summable (fun r : S => upperTailOddSumHead15 N a r.1) :=
        (hG_sum.comp_injective hf_inj).of_nonneg_of_le
          (fun r => by
            unfold upperTailOddSumHead15; split_ifs
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
                (div_nonneg vonMangoldt_nonneg (by positivity))
            · exact le_rfl)
          hb_le
      have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
        dsimp only [G]; split_ifs <;> positivity
      have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
      refine hle.trans ?_
      dsimp only [G]
      rw [tsum_mul_left]
      calc
        L_N * aCoeff *
            (∑' q : ℕ, if 1 ≤ q then (1 : ℝ) / ((q : ℝ) ^ 14) else 0)
          ≤ L_N * aCoeff * 2 :=
            mul_le_mul_of_nonneg_left tsum_inv_pow14_ge_one_le (mul_nonneg hLN_nn haCoeff_nn)
        _ = L_N * (2 * aCoeff) := by ring
  · have hzero : (∑' b : ℕ, upperTailOddSumHead15 N a b) = 0 := by
      have h0 : ∀ b : ℕ, upperTailOddSumHead15 N a b = 0 := by
        intro b
        unfold upperTailOddSumHead15
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        exact ha_valid ⟨h1, h2⟩
      simp_rw [h0, tsum_zero]
    rw [hzero]
    split_ifs <;> positivity

/-- Double `tsum` bound for the middle zone `upperTailSumMid15 N`: every active `(a, b)` satisfies
`a + b ≥ N` and `a + b < 6 a`, hence `a ≥ N / 6 + 1 ≥ 1667` and `b ≥ N / 6 + 1`, factoring into
`(∑_{m ≥ N / 6 + 1} 1 / m^14)^2 ≤ 1 / (N / 6)^26 ≤ (1 / (10 * 3^15)) * log(N + 3) / (N + 3)^15`. -/
private lemma tsum_upperTailSumMid15_le {N : ℕ} (hN : 10000 ≤ N) :
    (∑' a : ℕ, ∑' b : ℕ, upperTailSumMid15 N a b) ≤
      ((1 : ℝ) / (10 * (3 : ℝ) ^ 15)) *
        (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15)) := by
  let K : ℕ := N / 6 + 1
  have hK2 : 2 ≤ K := by dsimp only [K]; omega
  obtain ⟨hsumK, htsumK⟩ := summable_and_tsum_inv_pow14_ge_le hK2
  let g (m : ℕ) : ℝ := if K ≤ m then (1 : ℝ) / ((m : ℝ) ^ 14) else 0
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m => by dsimp only [g]; split_ifs <;> positivity
  have hpt : ∀ a b : ℕ, upperTailSumMid15 N a b ≤ g a * g b := by
    intro a b
    unfold upperTailSumMid15
    split_ifs with hc
    · rcases hc with ⟨ha3, hab, hdvd, hlt6⟩
      have hab_pos : 0 < a + b := by omega
      have hN_le_ab : N ≤ a + b := Nat.le_of_dvd hab_pos hdvd
      have haK : K ≤ a := by dsimp only [K]; omega
      have hbK : K ≤ b := by omega
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hloga : Λ a / (a : ℝ) ^ 15 ≤ (1 : ℝ) / ((a : ℝ) ^ 14) := by
        have h1 := Real.log_le_sub_one_of_pos ha_pos
        have hl : Λ a ≤ (a : ℝ) := by linarith [vonMangoldt_le_log (n := a)]
        calc
          Λ a / (a : ℝ) ^ 15 ≤ (a : ℝ) / (a : ℝ) ^ 15 :=
            div_le_div_of_nonneg_right hl (by positivity)
          _ = (1 : ℝ) / ((a : ℝ) ^ 14) := by
            rw [show (15 : ℕ) = 14 + 1 by rfl, pow_succ]; field_simp [ha_pos.ne']
      have hlogb : Λ b / (b : ℝ) ^ 15 ≤ (1 : ℝ) / ((b : ℝ) ^ 14) := by
        have h1 := Real.log_le_sub_one_of_pos hb_pos
        have hl : Λ b ≤ (b : ℝ) := by linarith [vonMangoldt_le_log (n := b)]
        calc
          Λ b / (b : ℝ) ^ 15 ≤ (b : ℝ) / (b : ℝ) ^ 15 :=
            div_le_div_of_nonneg_right hl (by positivity)
          _ = (1 : ℝ) / ((b : ℝ) ^ 14) := by
            rw [show (15 : ℕ) = 14 + 1 by rfl, pow_succ]; field_simp [hb_pos.ne']
      dsimp only [g]
      rw [if_pos haK, if_pos hbK]
      exact mul_le_mul hloga hlogb (div_nonneg vonMangoldt_nonneg (by positivity)) (by positivity)
    · exact mul_nonneg (hg_nn a) (hg_nn b)
  have hrow_sum : ∀ a : ℕ, Summable (upperTailSumMid15 N a) := fun a =>
    (hsumK.mul_left (g a)).of_nonneg_of_le
      (fun b => by
        unfold upperTailSumMid15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      (hpt a)
  have hrow_le : ∀ a : ℕ, (∑' b : ℕ, upperTailSumMid15 N a b) ≤ g a * (∑' b : ℕ, g b) := fun a =>
    (Summable.tsum_le_tsum (hpt a) (hrow_sum a) (hsumK.mul_left (g a))).trans_eq tsum_mul_left
  have houter_sum : Summable (fun a : ℕ => ∑' b : ℕ, upperTailSumMid15 N a b) :=
    (hsumK.mul_right (∑' b : ℕ, g b)).of_nonneg_of_le
      (fun a => tsum_nonneg fun b => by
        unfold upperTailSumMid15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      hrow_le
  have htot_le : (∑' a : ℕ, ∑' b : ℕ, upperTailSumMid15 N a b) ≤ (∑' a : ℕ, g a) ^ 2 := by
    calc
      (∑' a : ℕ, ∑' b : ℕ, upperTailSumMid15 N a b)
        ≤ ∑' a : ℕ, g a * (∑' b : ℕ, g b) :=
          Summable.tsum_le_tsum hrow_le houter_sum (hsumK.mul_right _)
      _ = (∑' a : ℕ, g a) ^ 2 := by rw [tsum_mul_right, sq]
  refine htot_le.trans ?_
  have hKm1 : K - 1 = N / 6 := by dsimp only [K]; omega
  have hg_le : (∑' a : ℕ, g a) ≤ (1 : ℝ) / (((N / 6 : ℕ) : ℝ) ^ 13) := by
    dsimp only [g]
    rwa [hKm1] at htsumK
  have hg_tot_nn : 0 ≤ ∑' a : ℕ, g a := tsum_nonneg hg_nn
  have hsq_le : (∑' a : ℕ, g a) ^ 2 ≤ (1 : ℝ) / (((N / 6 : ℕ) : ℝ) ^ 26) := by
    calc
      (∑' a : ℕ, g a) ^ 2 ≤ ((1 : ℝ) / (((N / 6 : ℕ) : ℝ) ^ 13)) ^ 2 :=
        pow_le_pow_left₀ hg_tot_nn hg_le 2
      _ = (1 : ℝ) / (((N / 6 : ℕ) : ℝ) ^ 26) := by
        rw [div_pow, one_pow, ← pow_mul]
  refine hsq_le.trans ?_
  -- For `N ≥ 10000`, `7 * (N / 6) ≥ N + 3` and `N + 3 ≥ 10003`, so `(N / 6)^26 ≥ ((N + 3) / 7)^26 ≫ 10 * 3^15 * (N + 3)^15`.
  have hN6_ge : ((N + 3 : ℕ) : ℝ) / 7 ≤ ((N / 6 : ℕ) : ℝ) := by
    have hnat : N + 3 ≤ 7 * (N / 6) := by omega
    have hreal : ((N + 3 : ℕ) : ℝ) ≤ 7 * ((N / 6 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]
  have hN3_pos : (0 : ℝ) < ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + 3 by omega)
  have hN3_ge : (10000 : ℝ) ≤ ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (show 10000 ≤ N + 3 by omega)
  have hpow26 : (((N + 3 : ℕ) : ℝ) / 7) ^ 26 ≤ ((N / 6 : ℕ) : ℝ) ^ 26 :=
    pow_le_pow_left₀ (by positivity) hN6_ge 26
  have hinv26 : (1 : ℝ) / (((N / 6 : ℕ) : ℝ) ^ 26) ≤ ((7 : ℝ) ^ 26) / (((N + 3 : ℕ) : ℝ) ^ 26) := by
    have h1 := one_div_le_one_div_of_le (by positivity) hpow26
    refine h1.trans_eq ?_
    rw [div_pow]
    field_simp [hN3_pos.ne']
  have h11_big : (10 : ℝ) * ((3 : ℝ) ^ 15) * ((7 : ℝ) ^ 26) ≤ (((N + 3 : ℕ) : ℝ) ^ 11) := by
    calc
      (10 : ℝ) * ((3 : ℝ) ^ 15) * ((7 : ℝ) ^ 26) ≤ (10000 : ℝ) ^ 11 := by norm_num
      _ ≤ (((N + 3 : ℕ) : ℝ) ^ 11) := pow_le_pow_left₀ (by norm_num) hN3_ge 11
  have hlogN3_ge1 : (1 : ℝ) ≤ Real.log ((N + 3 : ℕ) : ℝ) :=
    one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by linarith only [hN3_ge]))
  calc
    (1 : ℝ) / (((N / 6 : ℕ) : ℝ) ^ 26)
      ≤ ((7 : ℝ) ^ 26) / (((N + 3 : ℕ) : ℝ) ^ 26) := hinv26
    _ = (((7 : ℝ) ^ 26) / (((N + 3 : ℕ) : ℝ) ^ 11)) *
          ((1 : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15)) := by
        rw [show (26 : ℕ) = 11 + 15 by rfl, pow_add]
        ring
    _ ≤ ((1 : ℝ) / (10 * (3 : ℝ) ^ 15)) *
          (Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15)) := by
        have hfac1 : ((7 : ℝ) ^ 26) / (((N + 3 : ℕ) : ℝ) ^ 11) ≤ (1 : ℝ) / (10 * (3 : ℝ) ^ 15) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [h11_big]
        have hfac2 : (1 : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15) ≤
            Real.log ((N + 3 : ℕ) : ℝ) / (((N + 3 : ℕ) : ℝ) ^ 15) :=
          div_le_div_of_nonneg_right hlogN3_ge1 (by positivity)
        exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)

/-- **Deep-right-half-plane `(3, N + 3)` dominance on even witness moduli:**
for every `N` satisfying `IsEvenSaturationWitness N`,
`‖characterKernel N (29 / 2) (29 / 2) - diagonalSeries N 29‖ ≥ (1 / (4 * 3^15)) * (1 + log N) * N^(-15)`. -/
theorem norm_characterKernel_sub_diagonalSeries_twentyNineHalves_ge
    {N : ℕ} [NeZero N] (hw : IsEvenSaturationWitness N) :
    (1 / (4 * (3 : ℝ) ^ 15)) * (1 + Real.log (N : ℝ)) * ((N : ℝ) ^ (-(15 : ℝ))) ≤
      ‖characterKernel N (29 / 2 : ℂ) (29 / 2 : ℂ) - diagonalSeries N (29 : ℂ)‖ := by
  have hN10000 : 10000 ≤ N := hw.2.2.1
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  have h29 : ((29 / 2 : ℂ) + conj (29 / 2 : ℂ)) = (29 : ℂ) := by
    rw [show conj (29 / 2 : ℂ) = (29 / 2 : ℂ) by simpa using Complex.conj_ofReal (29 / 2 : ℝ)]
    norm_num
  have hoff := characterKernel_sub_diagonalSeries_eq_offDiagonal n
    (s := (29 / 2 : ℂ)) (z := (29 / 2 : ℂ)) (by norm_num) (by norm_num)
  rw [h29] at hoff
  rw [hoff]
  simp_rw [offDiagonalTerm_twentyNineHalves_eq]
  -- Pull `Complex.ofReal` outside the iterated `tsum` and take `.re ≤ ‖·‖`.
  have hu : Summable mangoldtPow15 := summable_mangoldtPow15
  have hreal_bound : ∀ k m : ℕ, |realOffDiag15 (n + 1) k m| ≤
      2 * mangoldtPow15 k * mangoldtPow15 m := by
    intro k m
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [realOffDiag15, offDiagonalCoeff, mangoldtPow15]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [realOffDiag15, offDiagonalCoeff, mangoldtPow15]
    unfold realOffDiag15 offDiagonalCoeff
    rw [if_neg (by omega), mangoldtPow15, if_neg hk.ne', mangoldtPow15, if_neg hm.ne']
    by_cases hcop : Nat.Coprime k (n + 1) ∧ Nat.Coprime m (n + 1)
    · rw [if_pos hcop, abs_div, abs_mul,
        abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg),
        abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) ^ 15) * ((m : ℝ) ^ 15))]
      have hind :
          |(if k ≠ m ∧ (k : ZMod (n + 1)) = (m : ZMod (n + 1)) then (1 : ℝ) else 0) -
            (if -((k : ZMod (n + 1))) = (m : ZMod (n + 1)) then (1 : ℝ) else 0)| ≤ 2 := by
        split_ifs <;> norm_num
      calc
        (Λ k * Λ m *
            |(if k ≠ m ∧ (k : ZMod (n + 1)) = (m : ZMod (n + 1)) then (1 : ℝ) else 0) -
              (if -((k : ZMod (n + 1))) = (m : ZMod (n + 1)) then (1 : ℝ) else 0)|) /
            ((k : ℝ) ^ 15 * (m : ℝ) ^ 15)
          ≤ (Λ k * Λ m * 2) / ((k : ℝ) ^ 15 * (m : ℝ) ^ 15) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hind (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))
              (by positivity)
        _ = 2 * (Λ k / (k : ℝ) ^ 15) * (Λ m / (m : ℝ) ^ 15) := by ring
    · rw [if_neg hcop, zero_div, abs_zero]
      have h1 := mangoldtPow15_nonneg k
      have h2 := mangoldtPow15_nonneg m
      rw [mangoldtPow15, if_neg hk.ne'] at h1
      rw [mangoldtPow15, if_neg hm.ne'] at h2
      positivity
  have hreal_row : ∀ k : ℕ, Summable (realOffDiag15 (n + 1) k) := fun k =>
    Summable.of_norm ((hu.mul_left (2 * mangoldtPow15 k)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun m => by rw [Real.norm_eq_abs]; exact hreal_bound k m)
  have hreal_outer : Summable (fun k : ℕ => ∑' m : ℕ, realOffDiag15 (n + 1) k m) := by
    refine Summable.of_norm ((hu.mul_right (2 * ∑' m : ℕ, mangoldtPow15 m)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_)
    have hnorm_row : Summable (fun m : ℕ => ‖realOffDiag15 (n + 1) k m‖) :=
      (hu.mul_left (2 * mangoldtPow15 k)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun m => by rw [Real.norm_eq_abs]; exact hreal_bound k m
    calc
      ‖∑' m : ℕ, realOffDiag15 (n + 1) k m‖
        ≤ ∑' m : ℕ, ‖realOffDiag15 (n + 1) k m‖ := norm_tsum_le_tsum_norm hnorm_row
      _ ≤ ∑' m : ℕ, (2 * mangoldtPow15 k) * mangoldtPow15 m :=
          Summable.tsum_le_tsum
            (fun m => by rw [Real.norm_eq_abs]; exact hreal_bound k m)
            hnorm_row (hu.mul_left _)
      _ = mangoldtPow15 k * (2 * ∑' m : ℕ, mangoldtPow15 m) := by
          rw [tsum_mul_left]; ring
  have hcast_tsum :
      (∑' k : ℕ, ∑' m : ℕ, ((realOffDiag15 (n + 1) k m : ℝ) : ℂ)) =
        (((∑' k : ℕ, ∑' m : ℕ, realOffDiag15 (n + 1) k m) : ℝ) : ℂ) := by
    have hinner : ∀ k : ℕ,
        (∑' m : ℕ, ((realOffDiag15 (n + 1) k m : ℝ) : ℂ)) =
          (((∑' m : ℕ, realOffDiag15 (n + 1) k m) : ℝ) : ℂ) :=
      fun _ => (Complex.ofReal_tsum _).symm
    simp_rw [hinner]
    exact (Complex.ofReal_tsum _).symm
  rw [hcast_tsum]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.ofReal_re]
  -- Bound `∑'_k ∑'_m remOffDiag15 (n + 1) k m` via the symmetric upper-triangular decomposition.
  let U (a b : ℕ) : ℝ :=
    upperTailOddDiff15 (n + 1) a b + upperTailOddSumHead15 (n + 1) a b +
      upperTailSumMid15 (n + 1) a b
  have hU_le_prod : ∀ a b : ℕ, 0 ≤ U a b ∧ U a b ≤ 3 * mangoldtPow15 a * mangoldtPow15 b := by
    intro a b
    have h0 : ∀ P : Prop, [Decidable P] →
        0 ≤ (if P then (Λ a / (a : ℝ) ^ 15) * (Λ b / (b : ℝ) ^ 15) else 0) ∧
        (if P then (Λ a / (a : ℝ) ^ 15) * (Λ b / (b : ℝ) ^ 15) else 0) ≤
          mangoldtPow15 a * mangoldtPow15 b := by
      intro P _
      split_ifs
      · refine ⟨mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity)), ?_⟩
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp [mangoldtPow15]
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp [mangoldtPow15]
        rw [mangoldtPow15, if_neg ha.ne', mangoldtPow15, if_neg hb.ne']
      · exact ⟨le_rfl, mul_nonneg (mangoldtPow15_nonneg a) (mangoldtPow15_nonneg b)⟩
    have hd := h0 (3 ≤ a ∧ ¬ (2 ∣ a) ∧ a < b ∧ ¬ (a = 3 ∧ b = (n + 1) + 3) ∧ (n + 1) ∣ b - a)
    have hsh := h0 (3 ≤ a ∧ ¬ (2 ∣ a) ∧ a < b ∧ b ≠ (n + 1) - 3 ∧ (n + 1) ∣ a + b ∧ 6 * a ≤ a + b)
    have hsm := h0 (3 ≤ a ∧ a < b ∧ (n + 1) ∣ a + b ∧ a + b < 6 * a)
    dsimp only [U, upperTailOddDiff15, upperTailOddSumHead15, upperTailSumMid15]
    exact ⟨by linarith [hd.1, hsh.1, hsm.1], by linarith [hd.2, hsh.2, hsm.2]⟩
  have hprod_u : Summable (fun p : ℕ × ℕ => 3 * mangoldtPow15 p.1 * mangoldtPow15 p.2) := by
    have hp := Summable.mul_of_nonneg hu hu mangoldtPow15_nonneg mangoldtPow15_nonneg
    refine (hp.mul_left 3).congr fun p => by ring
  have hU_unc : Summable (Function.uncurry U) :=
    hprod_u.of_nonneg_of_le (fun p => (hU_le_prod p.1 p.2).1) (fun p => (hU_le_prod p.1 p.2).2)
  have hU_row : ∀ a : ℕ, Summable (U a) := fun a =>
    (hu.mul_left (3 * mangoldtPow15 a)).of_nonneg_of_le
      (fun b => (hU_le_prod a b).1) (fun b => (hU_le_prod a b).2)
  have hU_col : ∀ b : ℕ, Summable (fun a => U a b) := fun b =>
    ((hu.mul_right (mangoldtPow15 b)).mul_left 3).of_nonneg_of_le
      (fun a => (hU_le_prod a b).1)
      (fun a => (hU_le_prod a b).2.trans_eq (by ring))
  have hU_outer1 : Summable (fun a : ℕ => ∑' b : ℕ, U a b) :=
    (hu.mul_right (3 * ∑' b : ℕ, mangoldtPow15 b)).of_nonneg_of_le
      (fun a => tsum_nonneg fun b => (hU_le_prod a b).1)
      (fun a => (Summable.tsum_le_tsum (fun b => (hU_le_prod a b).2) (hU_row a)
        (hu.mul_left _)).trans_eq (by rw [tsum_mul_left]; ring))
  have hU_outer2 : Summable (fun b : ℕ => ∑' a : ℕ, U a b) :=
    (hu.mul_right (3 * ∑' a : ℕ, mangoldtPow15 a)).of_nonneg_of_le
      (fun b => tsum_nonneg fun a => (hU_le_prod a b).1)
      (fun b => (Summable.tsum_le_tsum
        (fun a => (hU_le_prod a b).2.trans_eq (show 3 * mangoldtPow15 a * mangoldtPow15 b =
          (3 * mangoldtPow15 b) * mangoldtPow15 a by ring))
        (hU_col b) (hu.mul_left (3 * mangoldtPow15 b))).trans_eq (by rw [tsum_mul_left]; ring))
  have hU_swap : (∑' k : ℕ, ∑' m : ℕ, U m k) = ∑' a : ℕ, ∑' b : ℕ, U a b :=
    hU_unc.tsum_comm' hU_row hU_col
  have hrem_row : ∀ k : ℕ, Summable (remOffDiag15 (n + 1) k) := fun k =>
    ((hU_row k).add (hU_col k)).of_nonneg_of_le
      (fun _ => abs_nonneg _) (remOffDiag15_le_symm_odd_upper hw k)
  have hrem_row_le : ∀ k : ℕ,
      (∑' m : ℕ, remOffDiag15 (n + 1) k m) ≤ (∑' m : ℕ, U k m) + (∑' m : ℕ, U m k) := fun k =>
    (Summable.tsum_le_tsum (remOffDiag15_le_symm_odd_upper hw k) (hrem_row k)
      ((hU_row k).add (hU_col k))).trans_eq (Summable.tsum_add (hU_row k) (hU_col k))
  have hrem_outer : Summable (fun k : ℕ => ∑' m : ℕ, remOffDiag15 (n + 1) k m) :=
    (hU_outer1.add hU_outer2).of_nonneg_of_le
      (fun k => tsum_nonneg fun _ => abs_nonneg _) hrem_row_le
  have hrem_tot_le : (∑' k : ℕ, ∑' m : ℕ, remOffDiag15 (n + 1) k m) ≤
      2 * (∑' a : ℕ, ∑' b : ℕ, U a b) := by
    calc
      (∑' k : ℕ, ∑' m : ℕ, remOffDiag15 (n + 1) k m)
        ≤ ∑' k : ℕ, ((∑' m : ℕ, U k m) + (∑' m : ℕ, U m k)) :=
          Summable.tsum_le_tsum hrem_row_le hrem_outer (hU_outer1.add hU_outer2)
      _ = (∑' a : ℕ, ∑' b : ℕ, U a b) + (∑' k : ℕ, ∑' m : ℕ, U m k) :=
          Summable.tsum_add hU_outer1 hU_outer2
      _ = 2 * (∑' a : ℕ, ∑' b : ℕ, U a b) := by rw [hU_swap]; ring
  -- Bound `∑'_a ∑'_b U a b` by summing the three row bounds.
  obtain ⟨hsum7, htsum7⟩ := summable_and_tsum_inv_pow14_ge_le (K := 7) (by norm_num)
  let rowMaj (a : ℕ) : ℝ :=
    ((5 / 4 : ℝ) ^ 15) * (Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15)) *
      (if a = 3 then (1 / 16000 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15))
       else if a = 5 then 2 * (2 / ((5 : ℝ) ^ 15))
       else if 7 ≤ a then 2 * ((1 : ℝ) / ((a : ℝ) ^ 14))
       else 0)
  have hrowMaj_eq : rowMaj = fun a : ℕ =>
      (((5 / 4 : ℝ) ^ 15) * (Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15)) *
        ((1 / 16000 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15)))) * (if a = 3 then (1 : ℝ) else 0) +
      (((5 / 4 : ℝ) ^ 15) * (Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15)) *
        (2 * (2 / ((5 : ℝ) ^ 15)))) * (if a = 5 then (1 : ℝ) else 0) +
      (((5 / 4 : ℝ) ^ 15) * (Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15)) * 2) *
        (if 7 ≤ a then (1 : ℝ) / ((a : ℝ) ^ 14) else 0) := by
    ext a
    dsimp only [rowMaj]
    by_cases ha3 : a = 3
    · subst ha3
      rw [if_pos rfl, if_pos rfl, if_neg (by omega : ¬ (3 = 5)), if_neg (by omega : ¬ (7 ≤ 3))]
      ring
    · rw [if_neg ha3, if_neg ha3]
      by_cases ha5 : a = 5
      · subst ha5
        rw [if_pos rfl, if_pos rfl, if_neg (by omega : ¬ (7 ≤ 5))]
        ring
      · rw [if_neg ha5, if_neg ha5]
        by_cases ha7 : 7 ≤ a
        · rw [if_pos ha7, if_pos ha7]; ring
        · rw [if_neg ha7, if_neg ha7]; ring
  have hrowMaj_sum : Summable rowMaj := by
    rw [hrowMaj_eq]
    exact (((hasSum_ite_eq (3 : ℕ) (1 : ℝ)).summable.mul_left _).add
      ((hasSum_ite_eq (5 : ℕ) (1 : ℝ)).summable.mul_left _)).add (hsum7.mul_left _)
  have hrowMaj_tsum : (∑' a : ℕ, rowMaj a) ≤
      (((5 / 4 : ℝ) ^ 15) * ((1 / 16000 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15))) +
        ((5 / 4 : ℝ) ^ 15) * (2 * (2 / ((5 : ℝ) ^ 15))) +
        ((5 / 4 : ℝ) ^ 15) * 2 * ((1 : ℝ) / ((6 : ℝ) ^ 13))) *
        (Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15)) := by
    rw [hrowMaj_eq,
      Summable.tsum_add
        (((hasSum_ite_eq (3 : ℕ) (1 : ℝ)).summable.mul_left _).add
          ((hasSum_ite_eq (5 : ℕ) (1 : ℝ)).summable.mul_left _))
        (hsum7.mul_left _),
      Summable.tsum_add
        ((hasSum_ite_eq (3 : ℕ) (1 : ℝ)).summable.mul_left _)
        ((hasSum_ite_eq (5 : ℕ) (1 : ℝ)).summable.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_ite_eq, tsum_ite_eq, mul_one, mul_one]
    have h7_num : (1 : ℝ) / (((7 - 1 : ℕ) : ℝ) ^ 13) = (1 : ℝ) / ((6 : ℝ) ^ 13) := by norm_num
    rw [h7_num] at htsum7
    have hcoef_nn : 0 ≤ ((5 / 4 : ℝ) ^ 15) *
        (Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15)) * 2 := by
      have hl : 0 ≤ Real.log ((n + 1 + 3 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 + 3 by omega))
      positivity
    have hm := mul_le_mul_of_nonneg_left htsum7 hcoef_nn
    linarith only [hm]
  have hod_row : ∀ a : ℕ, Summable (upperTailOddDiff15 (n + 1) a) := fun a =>
    (hU_row a).of_nonneg_of_le
      (fun b => by
        unfold upperTailOddDiff15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      (fun b => by
        dsimp only [U]
        have hsh : 0 ≤ upperTailOddSumHead15 (n + 1) a b := by
          unfold upperTailOddSumHead15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        have hsm : 0 ≤ upperTailSumMid15 (n + 1) a b := by
          unfold upperTailSumMid15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        linarith only [hsh, hsm])
  have hosh_row : ∀ a : ℕ, Summable (upperTailOddSumHead15 (n + 1) a) := fun a =>
    (hU_row a).of_nonneg_of_le
      (fun b => by
        unfold upperTailOddSumHead15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      (fun b => by
        dsimp only [U]
        have hd : 0 ≤ upperTailOddDiff15 (n + 1) a b := by
          unfold upperTailOddDiff15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        have hsm : 0 ≤ upperTailSumMid15 (n + 1) a b := by
          unfold upperTailSumMid15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        linarith only [hd, hsm])
  have hsm_row : ∀ a : ℕ, Summable (upperTailSumMid15 (n + 1) a) := fun a =>
    (hU_row a).of_nonneg_of_le
      (fun b => by
        unfold upperTailSumMid15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      (fun b => by
        dsimp only [U]
        have hd : 0 ≤ upperTailOddDiff15 (n + 1) a b := by
          unfold upperTailOddDiff15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        have hsh : 0 ≤ upperTailOddSumHead15 (n + 1) a b := by
          unfold upperTailOddSumHead15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        linarith only [hd, hsh])
  have hod_outer : Summable (fun a : ℕ => ∑' b : ℕ, upperTailOddDiff15 (n + 1) a b) :=
    hrowMaj_sum.of_nonneg_of_le
      (fun a => tsum_nonneg fun b => by
        unfold upperTailOddDiff15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      (tsum_upperTailOddDiff15_row_le hN10000)
  have hosh_outer : Summable (fun a : ℕ => ∑' b : ℕ, upperTailOddSumHead15 (n + 1) a b) :=
    hrowMaj_sum.of_nonneg_of_le
      (fun a => tsum_nonneg fun b => by
        unfold upperTailOddSumHead15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      (tsum_upperTailOddSumHead15_row_le hN10000)
  have hsm_outer : Summable (fun a : ℕ => ∑' b : ℕ, upperTailSumMid15 (n + 1) a b) :=
    hU_outer1.of_nonneg_of_le
      (fun a => tsum_nonneg fun b => by
        unfold upperTailSumMid15; split_ifs
        · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
            (div_nonneg vonMangoldt_nonneg (by positivity))
        · exact le_rfl)
      (fun a => Summable.tsum_le_tsum (fun b => by
        dsimp only [U]
        have hd : 0 ≤ upperTailOddDiff15 (n + 1) a b := by
          unfold upperTailOddDiff15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        have hsh : 0 ≤ upperTailOddSumHead15 (n + 1) a b := by
          unfold upperTailOddSumHead15; split_ifs
          · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity))
              (div_nonneg vonMangoldt_nonneg (by positivity))
          · exact le_rfl
        linarith only [hd, hsh]) (hsm_row a) (hU_row a))
  have hU_tot : (∑' a : ℕ, ∑' b : ℕ, U a b) =
      (∑' a : ℕ, ∑' b : ℕ, upperTailOddDiff15 (n + 1) a b) +
      (∑' a : ℕ, ∑' b : ℕ, upperTailOddSumHead15 (n + 1) a b) +
      (∑' a : ℕ, ∑' b : ℕ, upperTailSumMid15 (n + 1) a b) := by
    have hinner : ∀ a : ℕ, (∑' b : ℕ, U a b) =
        (∑' b : ℕ, upperTailOddDiff15 (n + 1) a b) +
        (∑' b : ℕ, upperTailOddSumHead15 (n + 1) a b) +
        (∑' b : ℕ, upperTailSumMid15 (n + 1) a b) := fun a => by
      dsimp only [U]
      rw [Summable.tsum_add ((hod_row a).add (hosh_row a)) (hsm_row a),
        Summable.tsum_add (hod_row a) (hosh_row a)]
    simp_rw [hinner]
    rw [Summable.tsum_add (hod_outer.add hosh_outer) hsm_outer,
      Summable.tsum_add hod_outer hosh_outer]
  have hod_tot := (Summable.tsum_le_tsum (tsum_upperTailOddDiff15_row_le hN10000)
    hod_outer hrowMaj_sum).trans hrowMaj_tsum
  have hosh_tot := (Summable.tsum_le_tsum (tsum_upperTailOddSumHead15_row_le hN10000)
    hosh_outer hrowMaj_sum).trans hrowMaj_tsum
  have hsm_tot := tsum_upperTailSumMid15_le hN10000
  -- Combine `realOffDiag15 ≥ domOffDiag15 - remOffDiag15`.
  have hdom_bounds : ∀ k m : ℕ,
      0 ≤ domOffDiag15 (n + 1) k m ∧
        domOffDiag15 (n + 1) k m ≤ 2 * mangoldtPow15 k * mangoldtPow15 m := by
    intro k m
    obtain ⟨hv1, hv2⟩ := realOffDiag15_three_pair_eq hw
    unfold domOffDiag15
    split_ifs with hpair
    · refine ⟨?_, (le_abs_self _).trans (hreal_bound k m)⟩
      have hl3 : 0 ≤ Real.log 3 := zero_le_one.trans one_lt_log_three.le
      have hlN : 0 ≤ Real.log ((n + 1 + 3 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 + 3 by omega))
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hv1]; positivity
      · rw [hv2]; positivity
    · exact ⟨le_rfl, mul_nonneg
        (mul_nonneg zero_le_two (mangoldtPow15_nonneg k)) (mangoldtPow15_nonneg m)⟩
  have hdom_row : ∀ k : ℕ, Summable (domOffDiag15 (n + 1) k) := fun k =>
    (hu.mul_left (2 * mangoldtPow15 k)).of_nonneg_of_le
      (fun m => (hdom_bounds k m).1) (fun m => (hdom_bounds k m).2)
  have hdom_outer : Summable (fun k : ℕ => ∑' m : ℕ, domOffDiag15 (n + 1) k m) :=
    (hu.mul_right (2 * ∑' m : ℕ, mangoldtPow15 m)).of_nonneg_of_le
      (fun k => tsum_nonneg fun m => (hdom_bounds k m).1)
      (fun k => (Summable.tsum_le_tsum (fun m => (hdom_bounds k m).2) (hdom_row k)
        (hu.mul_left _)).trans_eq (by rw [tsum_mul_left]; ring))
  have hpt_lower : ∀ k m : ℕ,
      domOffDiag15 (n + 1) k m - remOffDiag15 (n + 1) k m ≤ realOffDiag15 (n + 1) k m := by
    intro k m
    unfold remOffDiag15
    have h := neg_abs_le (realOffDiag15 (n + 1) k m - domOffDiag15 (n + 1) k m)
    linarith only [h]
  have hrow_lower : ∀ k : ℕ,
      (∑' m : ℕ, domOffDiag15 (n + 1) k m) - (∑' m : ℕ, remOffDiag15 (n + 1) k m) ≤
        ∑' m : ℕ, realOffDiag15 (n + 1) k m := fun k => by
    rw [← Summable.tsum_sub (hdom_row k) (hrem_row k)]
    exact Summable.tsum_le_tsum (hpt_lower k) ((hdom_row k).sub (hrem_row k)) (hreal_row k)
  have htot_lower :
      (∑' k : ℕ, ∑' m : ℕ, domOffDiag15 (n + 1) k m) -
          (∑' k : ℕ, ∑' m : ℕ, remOffDiag15 (n + 1) k m) ≤
        ∑' k : ℕ, ∑' m : ℕ, realOffDiag15 (n + 1) k m := by
    rw [← Summable.tsum_sub hdom_outer hrem_outer]
    exact Summable.tsum_le_tsum hrow_lower (hdom_outer.sub hrem_outer) hreal_outer
  rw [tsum_domOffDiag15_eq hw] at htot_lower
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := one_lt_log_three
  have hN3_ge : (10003 : ℝ) ≤ ((n + 1 + 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 10003 ≤ n + 1 + 3 by omega)
  have hlogN3_pos : 0 < Real.log ((n + 1 + 3 : ℕ) : ℝ) :=
    zero_lt_one.trans (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by linarith only [hN3_ge])))
  let E : ℝ := Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15)
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  -- Numerical comparison: `2 * log 3 / 3^15 - 2 * U_tot ≥ (1 / 3^15) * E`.
  have hrem_small : (∑' k : ℕ, ∑' m : ℕ, remOffDiag15 (n + 1) k m) ≤
      ((1 : ℝ) / ((3 : ℝ) ^ 15) * Real.log 3) * E := by
    have hc1 : (4 : ℝ) * (((5 / 4 : ℝ) ^ 15) * (1 / 16000 : ℝ)) ≤ (1 / 4 : ℝ) := by norm_num
    have hc2 : (4 : ℝ) * (((5 / 4 : ℝ) ^ 15) * (2 * (2 / ((5 : ℝ) ^ 15))) +
        ((5 / 4 : ℝ) ^ 15) * 2 * ((1 : ℝ) / ((6 : ℝ) ^ 13))) +
        (2 : ℝ) * ((1 : ℝ) / (10 * (3 : ℝ) ^ 15)) ≤
        (3 / 4 : ℝ) * ((1 : ℝ) / ((3 : ℝ) ^ 15)) := by norm_num
    have hcomb : 2 * (∑' a : ℕ, ∑' b : ℕ, U a b) ≤
        ((1 / 4 : ℝ) * (Real.log 3 / ((3 : ℝ) ^ 15)) +
          (3 / 4 : ℝ) * ((1 : ℝ) / ((3 : ℝ) ^ 15))) * E := by
      rw [hU_tot]
      dsimp only [E] at hc1 hc2 ⊢
      have hlog3E_nn : 0 ≤ (Real.log 3 / ((3 : ℝ) ^ 15)) * E := by positivity
      have h1 := mul_le_mul_of_nonneg_right hc1 hlog3E_nn
      have h2 := mul_le_mul_of_nonneg_right hc2 hE_pos.le
      linarith only [hod_tot, hosh_tot, hsm_tot, h1, h2]
    refine (hrem_tot_le.trans hcomb).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hE_pos.le
    have : (1 : ℝ) / ((3 : ℝ) ^ 15) ≤ Real.log 3 / ((3 : ℝ) ^ 15) :=
      div_le_div_of_nonneg_right hlog3_gt1.le (by positivity)
    linarith only [this]
  have hmain_E : ((1 : ℝ) / ((3 : ℝ) ^ 15)) * E ≤
      ∑' k : ℕ, ∑' m : ℕ, realOffDiag15 (n + 1) k m := by
    have hdom_rewrite :
        (2 * Real.log 3 * Real.log ((n + 1 + 3 : ℕ) : ℝ)) /
          (((3 : ℝ) ^ 15) * (((n + 1 + 3 : ℕ) : ℝ) ^ 15)) =
        ((2 : ℝ) / ((3 : ℝ) ^ 15) * Real.log 3) * E := by
      dsimp only [E]; ring
    rw [hdom_rewrite] at htot_lower
    have h1 : ((1 : ℝ) / ((3 : ℝ) ^ 15)) * E ≤ ((1 : ℝ) / ((3 : ℝ) ^ 15) * Real.log 3) * E :=
      mul_le_mul_of_nonneg_right
        (by nlinarith only [hlog3_gt1, show (0 : ℝ) < (1 : ℝ) / ((3 : ℝ) ^ 15) by norm_num])
        hE_pos.le
    linarith only [htot_lower, hrem_small, h1]
  -- Convert `log(N + 3) / (N + 3)^15` to `(1 / 4) * (1 + log N) * N^(-15)` for `N = n + 1 ≥ 10000`.
  refine le_trans ?_ hmain_E
  have hNR_ge : (10000 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN10000
  have hNR_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hNR_ge]
  have hlog_ge : (1 / 2 : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log ((n + 1 + 3 : ℕ) : ℝ) := by
    have h1_le_log : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by linarith only [hNR_ge]))
    have hmono : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 + 3 : ℕ) : ℝ) :=
      Real.log_le_log hNR_pos (by exact_mod_cast (show n + 1 ≤ n + 1 + 3 by omega))
    linarith only [h1_le_log, hmono]
  have hpow15_le : (((n + 1 + 3 : ℕ) : ℝ) ^ 15) ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ 15) := by
    have hrat : ((n + 1 + 3 : ℕ) : ℝ) ≤ (10003 / 10000 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have h1 : (10000 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hN10000
      push_cast
      linarith only [h1]
    calc
      (((n + 1 + 3 : ℕ) : ℝ) ^ 15)
        ≤ ((10003 / 10000 : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 15 :=
          pow_le_pow_left₀ (by positivity) hrat 15
      _ = ((10003 / 10000 : ℝ) ^ 15) * (((n + 1 : ℕ) : ℝ) ^ 15) := mul_pow _ _ 15
      _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ 15) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hrpow_inv : ((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ)) = (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 15) := by
    rw [Real.rpow_neg hNR_pos.le, show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  rw [hrpow_inv]
  dsimp only [E]
  have hdiv_step :
      ((1 / 2 : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ))) / (2 * (((n + 1 : ℕ) : ℝ) ^ 15)) ≤
        Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15) := by
    calc
      ((1 / 2 : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ))) / (2 * (((n + 1 : ℕ) : ℝ) ^ 15))
        ≤ Real.log ((n + 1 + 3 : ℕ) : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) ^ 15)) :=
          div_le_div_of_nonneg_right hlog_ge (by positivity)
      _ ≤ Real.log ((n + 1 + 3 : ℕ) : ℝ) / (((n + 1 + 3 : ℕ) : ℝ) ^ 15) :=
          div_le_div_of_nonneg_left hlogN3_pos.le (by positivity) hpow15_le
  have hmul := mul_le_mul_of_nonneg_left hdiv_step (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((3 : ℝ) ^ 15))
  refine le_trans (le_of_eq ?_) hmul
  ring

/-! ## Part III: Reverse Hadamard Three-Lines Right-Edge Saturation on Even Moduli -/

/-- Holomorphic quartically Hardy-damped off-diagonal difference along `ζ ↦ (ζ, conj ζ)`. -/
def quarticDampedCharDiff (N : ℕ) [NeZero N] (ζ : ℂ) : ℂ :=
  (characterKernel N ζ (conj ζ) - diagonalSeries N (ζ + ζ)) / ((1 + ζ) ^ 4)

private lemma one_le_norm_one_add_of_nonneg {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    1 ≤ ‖1 + ζ‖ := by
  have hr := Complex.re_le_norm (1 + ζ)
  simp only [Complex.add_re, Complex.one_re] at hr
  linarith only [hr, hζ]

private lemma differentiableAt_quarticDampedCharDiff (n : ℕ) {ζ : ℂ}
    (hζ : stage2StripEdge < ζ.re) :
    DifferentiableAt ℂ (quarticDampedCharDiff (n + 1)) ζ := by
  have hpos_edge : (0 : ℝ) < stage2StripEdge := by unfold stage2StripEdge; norm_num
  have hζ_pos : 0 < ζ.re := hpos_edge.trans hζ
  have hchar : DifferentiableAt ℂ (fun u => characterKernel (n + 1) u (conj u)) ζ := by
    unfold characterKernel
    apply (differentiableAt_const _).mul
    apply DifferentiableAt.fun_sum
    intro χ hχ
    have hn : χ ≠ 1 := odd_ne_principal (mem_filter.mp hχ).2
    have hd1 : DifferentiableAt ℂ (characterFeature χ) ζ :=
      (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hn hζ).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun u => star (characterFeature χ (conj u))) ζ := by
      simp only [RCLike.star_def]
      have ha := (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hn
        (s := conj ζ) (by simpa using hζ)).differentiableAt
      have hcc := ha.conj_conj
      rw [Complex.conj_conj] at hcc
      simpa only [Function.comp_def] using hcc
    exact hd1.mul hd2
  have hdiag : DifferentiableAt ℂ (fun u => diagonalSeries (n + 1) (u + u)) ζ :=
    (diagonalSeries_differentiableAt (n + 1)
      (by rw [Complex.add_re]; exact add_pos hζ_pos hζ_pos)).comp ζ
      (differentiableAt_id.add differentiableAt_id)
  have hden : DifferentiableAt ℂ (fun u : ℂ => (1 + u) ^ 4) ζ :=
    ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).pow 4
  have hden_ne : (1 + ζ) ^ 4 ≠ 0 := by
    apply pow_ne_zero 4
    intro h0
    have h1 := one_le_norm_one_add_of_nonneg hζ_pos.le
    rw [h0, norm_zero] at h1
    norm_num at h1
  exact (hchar.sub hdiag).div hden hden_ne

private lemma exists_witness_damped_right_edge_lower_bound {η : ℝ} (hη : 0 < η) (hη_top : η < 14) :
    ∃ c_edge : ℝ, 0 < c_edge ∧ ∀ {N : ℕ} [NeZero N],
      IsEvenSaturationWitness N →
        ∃ t : ℝ,
          let ζ : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
          c_edge * (1 + Real.log (N : ℝ)) * ((N : ℝ) ^ (-(1 + η))) ≤
            ‖characterKernel N ζ (conj ζ) - diagonalSeries N (ζ + ζ)‖ /
              ‖1 + ζ‖ ^ 4 := by
  let σ₁ : ℝ := 1 / 2 + η
  let σ₂ : ℝ := 39 / 2
  have hlu : σ₁ < σ₂ := by dsimp only [σ₁, σ₂]; linarith only [hη_top]
  let θ : ℝ := (29 / 2 - σ₁) / (σ₂ - σ₁)
  have hθ_pos : 0 < θ := div_pos (by dsimp only [σ₁]; linarith only [hη_top]) (sub_pos.mpr hlu)
  have hθ_lt1 : θ < 1 := (div_lt_one (sub_pos.mpr hlu)).mpr (by norm_num [σ₂])
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  obtain ⟨C₁, hC₁_pos, hstrip_bd_raw⟩ := norm_characterKernel_sub_diagonalSeries_le_log_mul_rpow hη
  obtain ⟨C₂, hC₂_pos, hright_bd_raw⟩ :=
    norm_characterKernel_sub_diagonalSeries_le_log_mul_rpow (η := 19) (by norm_num)
  let c_int : ℝ := (1 / (4 * (3 : ℝ) ^ 15)) / ((31 / 2 : ℝ) ^ 4)
  have hc_int_pos : 0 < c_int := by dsimp only [c_int]; positivity
  let c_edge : ℝ := (1 / 2) * (c_int * C₂ ^ (-θ)) ^ (1 / (1 - θ))
  have hc_edge_pos : 0 < c_edge := by dsimp only [c_edge]; positivity
  refine ⟨c_edge, hc_edge_pos, ?_⟩
  intro N _hNe hw
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨n, rfl⟩
  by_contra hnot
  simp only [not_exists, not_le] at hnot
  let L_N : ℝ := 1 + Real.log ((n + 1 : ℕ) : ℝ)
  have hLN_pos : 0 < L_N := by
    dsimp only [L_N]
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    linarith [Real.log_nonneg h1]
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
  let A_left : ℝ := c_edge * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η)))
  let B_right : ℝ := C₂ * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ)))
  have hF_diff : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂,
      DifferentiableAt ℂ (quarticDampedCharDiff (n + 1)) ζ := by
    intro ζ hζ
    have hre : σ₁ ≤ ζ.re := hζ.1
    have hedge : stage2StripEdge < ζ.re := by
      unfold stage2StripEdge
      dsimp only [σ₁] at hre
      linarith only [hre, hη]
    exact differentiableAt_quarticDampedCharDiff n hedge
  have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip σ₁ σ₂) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂ :=
    closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hF_dcc : DiffContOnCl ℂ (quarticDampedCharDiff (n + 1))
      (Complex.HadamardThreeLines.verticalStrip σ₁ σ₂) :=
    ⟨fun ζ hζ => (hF_diff ζ ⟨hζ.1.le, hζ.2.le⟩).differentiableWithinAt,
     fun ζ hζ => (hF_diff ζ (hcl_sub hζ)).continuousAt.continuousWithinAt⟩
  have hF_bdd : BddAbove
      ((norm ∘ quarticDampedCharDiff (n + 1)) ''
        Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂) := by
    refine ⟨C₁ * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))), ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    have hs_re : 1 / 2 + η ≤ ζ.re := hζ.1
    have hz_re : 1 / 2 + η ≤ (conj ζ).re := by rw [Complex.conj_re]; exact hs_re
    have hnum := hstrip_bd_raw n ζ (conj ζ) hs_re hz_re
    rw [Complex.conj_conj] at hnum
    have hden1 : 1 ≤ ‖1 + ζ‖ := one_le_norm_one_add_of_nonneg (by linarith only [hs_re, hη])
    have hden4 : 1 ≤ ‖1 + ζ‖ ^ 4 := one_le_pow₀ hden1
    simp only [Function.comp_apply, quarticDampedCharDiff, norm_div, norm_pow]
    calc
      ‖characterKernel (n + 1) ζ (conj ζ) - diagonalSeries (n + 1) (ζ + ζ)‖ / ‖1 + ζ‖ ^ 4
        ≤ ‖characterKernel (n + 1) ζ (conj ζ) - diagonalSeries (n + 1) (ζ + ζ)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden4
      _ = ‖characterKernel (n + 1) ζ (conj ζ) - diagonalSeries (n + 1) (ζ + ζ)‖ := div_one _
      _ ≤ C₁ * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) := hnum
  have hleft_edge : ∀ ζ ∈ Complex.re ⁻¹' {σ₁},
      ‖quarticDampedCharDiff (n + 1) ζ‖ ≤ A_left := by
    intro ζ hζ
    have hζ_re : ζ.re = σ₁ := hζ
    have hζ_eq : ζ = ((1 / 2 + η : ℝ) : ℂ) + (ζ.im : ℂ) * I := by
      apply Complex.ext
      · simp [hζ_re, σ₁]
      · simp
    have hlt := hnot ζ.im
    rw [hζ_eq, quarticDampedCharDiff, norm_div, norm_pow]
    exact hlt.le
  have hright_edge : ∀ ζ ∈ Complex.re ⁻¹' {σ₂},
      ‖quarticDampedCharDiff (n + 1) ζ‖ ≤ B_right := by
    intro ζ hζ
    have hζ_re : ζ.re = σ₂ := hζ
    have hs_re : 1 / 2 + (19 : ℝ) ≤ ζ.re := by rw [hζ_re]; norm_num [σ₂]
    have hz_re : 1 / 2 + (19 : ℝ) ≤ (conj ζ).re := by rw [Complex.conj_re]; exact hs_re
    have hnum := hright_bd_raw n ζ (conj ζ) hs_re hz_re
    rw [Complex.conj_conj, show (1 : ℝ) + 19 = 20 by norm_num] at hnum
    have hden1 : 1 ≤ ‖1 + ζ‖ := one_le_norm_one_add_of_nonneg (by linarith only [hs_re])
    have hden4 : 1 ≤ ‖1 + ζ‖ ^ 4 := one_le_pow₀ hden1
    rw [quarticDampedCharDiff, norm_div, norm_pow]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden4).trans
      ((div_one _).trans_le hnum)
  have hz_mem : (29 / 2 : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂ := by
    show ((29 / 2 : ℂ)).re ∈ Icc σ₁ σ₂
    have hre29 : ((29 / 2 : ℂ)).re = (29 / 2 : ℝ) := by norm_num
    rw [hre29]
    exact ⟨by dsimp only [σ₁]; linarith only [hη_top], by dsimp only [σ₂]; norm_num⟩
  have hthree := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := quarticDampedCharDiff (n + 1)) (z := (29 / 2 : ℂ))
    (a := A_left) (b := B_right)
    hlu hz_mem hF_dcc hF_bdd hleft_edge hright_edge
  have hz_re : ((29 / 2 : ℂ)).re = (29 / 2 : ℝ) := by norm_num
  rw [hz_re] at hthree
  change ‖quarticDampedCharDiff (n + 1) (29 / 2 : ℂ)‖ ≤
    A_left ^ (1 - θ) * B_right ^ θ at hthree
  -- Lower bound at `z = 29 / 2` from Part II.
  have hint_raw := norm_characterKernel_sub_diagonalSeries_twentyNineHalves_ge hw
  have h29_29 : ((29 / 2 : ℂ) + (29 / 2 : ℂ)) = (29 : ℂ) := by norm_num
  have hconj29 : conj (29 / 2 : ℂ) = (29 / 2 : ℂ) := by
    simpa using Complex.conj_ofReal (29 / 2 : ℝ)
  have hden29 : ‖(1 : ℂ) + (29 / 2 : ℂ)‖ ^ 4 = ((31 / 2 : ℝ) ^ 4) := by
    have h31 : (1 : ℂ) + (29 / 2 : ℂ) = ((31 / 2 : ℝ) : ℂ) := by norm_num
    rw [h31, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hint_damped : c_int * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ))) ≤
      ‖quarticDampedCharDiff (n + 1) (29 / 2 : ℂ)‖ := by
    rw [quarticDampedCharDiff, norm_div, norm_pow, hconj29, h29_29, hden29]
    have hdiv := div_le_div_of_nonneg_right hint_raw (by norm_num : (0 : ℝ) ≤ (31 / 2 : ℝ) ^ 4)
    refine le_trans (le_of_eq ?_) hdiv
    dsimp only [c_int, L_N]
    ring
  -- Simplify `A_left ^ (1 - θ) * B_right ^ θ = c_edge ^ (1 - θ) * C₂ ^ θ * L_N * (n + 1)^(-15)`.
  have hexp_id : (-(1 + η)) * (1 - θ) + (-(20 : ℝ)) * θ = -(15 : ℝ) := by
    have hθ_eq : θ = (14 - η) / (19 - η) := by dsimp only [θ, σ₁, σ₂]; ring
    have h19 : (19 : ℝ) - η ≠ 0 := by linarith only [hη_top]
    rw [hθ_eq, one_sub_div h19, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h19]
    ring
  have hA_pow :
      A_left ^ (1 - θ) =
        c_edge ^ (1 - θ) * L_N ^ (1 - θ) *
          (((n + 1 : ℕ) : ℝ) ^ (-(1 + η) * (1 - θ))) := by
    dsimp only [A_left]
    rw [Real.mul_rpow (mul_nonneg hc_edge_pos.le hLN_pos.le) (Real.rpow_nonneg hN_pos.le _),
      Real.mul_rpow hc_edge_pos.le hLN_pos.le, ← Real.rpow_mul hN_pos.le]
  have hB_pow :
      B_right ^ θ =
        C₂ ^ θ * L_N ^ θ * (((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ) * θ)) := by
    dsimp only [B_right]
    rw [Real.mul_rpow (mul_nonneg hC₂_pos.le hLN_pos.le) (Real.rpow_nonneg hN_pos.le _),
      Real.mul_rpow hC₂_pos.le hLN_pos.le, ← Real.rpow_mul hN_pos.le]
  have hinterp_eq :
      A_left ^ (1 - θ) * B_right ^ θ =
        (c_edge ^ (1 - θ) * C₂ ^ θ) * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ))) := by
    rw [hA_pow, hB_pow]
    have hLN_comb : L_N ^ (1 - θ) * L_N ^ θ = L_N := by
      rw [← Real.rpow_add hLN_pos, sub_add_cancel, Real.rpow_one]
    have hN_comb :
        (((n + 1 : ℕ) : ℝ) ^ (-(1 + η) * (1 - θ))) *
          (((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ) * θ)) =
        (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ))) := by
      rw [← Real.rpow_add hN_pos, hexp_id]
    calc
      c_edge ^ (1 - θ) * L_N ^ (1 - θ) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η) * (1 - θ))) *
          (C₂ ^ θ * L_N ^ θ * (((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ) * θ)))
        = (c_edge ^ (1 - θ) * C₂ ^ θ) * (L_N ^ (1 - θ) * L_N ^ θ) *
            ((((n + 1 : ℕ) : ℝ) ^ (-(1 + η) * (1 - θ))) *
              (((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ) * θ))) := by ring
      _ = (c_edge ^ (1 - θ) * C₂ ^ θ) * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ))) := by
          rw [hLN_comb, hN_comb]
  have hcedge_eval : c_edge ^ (1 - θ) * C₂ ^ θ = ((1 / 2 : ℝ) ^ (1 - θ)) * c_int := by
    dsimp only [c_edge]
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by positivity),
      one_div_mul_cancel h1θ_pos.ne', Real.rpow_one]
    have hcancel : C₂ ^ (-θ) * C₂ ^ θ = 1 := by
      rw [← Real.rpow_add hC₂_pos, neg_add_cancel, Real.rpow_zero]
    calc
      ((1 / 2 : ℝ) ^ (1 - θ)) * (c_int * C₂ ^ (-θ)) * C₂ ^ θ
        = ((1 / 2 : ℝ) ^ (1 - θ)) * c_int * (C₂ ^ (-θ) * C₂ ^ θ) := by ring
      _ = ((1 / 2 : ℝ) ^ (1 - θ)) * c_int := by rw [hcancel, mul_one]
  have hhalf_lt1 : ((1 / 2 : ℝ) ^ (1 - θ)) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) h1θ_pos
  have hstrict :
      A_left ^ (1 - θ) * B_right ^ θ <
        c_int * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ))) := by
    rw [hinterp_eq, hcedge_eval]
    have hpos_tail : 0 < c_int * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ))) := by positivity
    calc
      (((1 / 2 : ℝ) ^ (1 - θ)) * c_int) * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ)))
        = ((1 / 2 : ℝ) ^ (1 - θ)) * (c_int * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ)))) := by ring
      _ < 1 * (c_int * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ)))) :=
          mul_lt_mul_of_pos_right hhalf_lt1 hpos_tail
      _ = c_int * L_N * (((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ))) := one_mul _
  exact not_lt_of_ge (hint_damped.trans hthree) hstrict

/-- **Reverse Hadamard Three-Lines `Ω_η((1 + log(2 M)) (2 M)^{-(1 + η)})` saturation with quartic
Hardy damping:** for every `η ∈ (0, 14)`, there exists `c_edge > 0` such that on every even witness
modulus `2 M` (hence for arbitrarily large even targets `2 M`), the vertical line `Re ζ = 1 / 2 + η`
attains
`‖characterKernel (2 M) (1 / 2 + η + i t) (1 / 2 + η - i t) - diagonalSeries (2 M) (1 + 2 η + 2 i t)‖ / ‖1 + (1 / 2 + η + i t)‖^4 ≥ c_edge * (1 + log(2 M)) * (2 M)^{-(1 + η)}`. -/
theorem exists_even_damped_right_edge_lower_bound {η : ℝ} (hη : 0 < η) (hη_top : η < 14) :
    ∃ c_edge : ℝ, 0 < c_edge ∧ ∀ {M : ℕ} [NeZero (2 * M)],
      IsEvenSaturationWitness (2 * M) →
        ∃ t : ℝ,
          let ζ : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
          c_edge * (1 + Real.log ((2 * M : ℕ) : ℝ)) * (((2 * M : ℕ) : ℝ) ^ (-(1 + η))) ≤
            ‖characterKernel (2 * M) ζ (conj ζ) - diagonalSeries (2 * M) (ζ + ζ)‖ /
              ‖1 + ζ‖ ^ 4 := by
  obtain ⟨c_edge, hc_pos, hN⟩ := exists_witness_damped_right_edge_lower_bound hη hη_top
  exact ⟨c_edge, hc_pos, fun hw => hN hw⟩

/-- **Undamped right-half-plane `Ω_η((1 + log(2 M)) (2 M)^{-(1 + η)})` saturation on even moduli:**
immediate corollary of `exists_even_damped_right_edge_lower_bound` using `‖1 + ζ‖^4 ≥ 1` on
`Re ζ = 1 / 2 + η > 0`. -/
theorem exists_even_undamped_right_edge_lower_bound {η : ℝ} (hη : 0 < η) (hη_top : η < 14) :
    ∃ c_edge : ℝ, 0 < c_edge ∧ ∀ {M : ℕ} [NeZero (2 * M)],
      IsEvenSaturationWitness (2 * M) →
        ∃ t : ℝ,
          let ζ : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
          c_edge * (1 + Real.log ((2 * M : ℕ) : ℝ)) * (((2 * M : ℕ) : ℝ) ^ (-(1 + η))) ≤
            ‖characterKernel (2 * M) ζ (conj ζ) - diagonalSeries (2 * M) (ζ + ζ)‖ := by
  obtain ⟨c_edge, hc_pos, hdamped⟩ := exists_even_damped_right_edge_lower_bound hη hη_top
  refine ⟨c_edge, hc_pos, ?_⟩
  intro M _hNe hw
  obtain ⟨t, ht⟩ := hdamped hw
  refine ⟨t, ?_⟩
  let ζ : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I
  have hζ_re : 0 ≤ ζ.re := by
    simp only [ζ, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
    linarith only [hη]
  have hden4 : 1 ≤ ‖1 + ζ‖ ^ 4 := one_le_pow₀ (one_le_norm_one_add_of_nonneg hζ_re)
  exact ht.trans ((div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden4).trans_eq (div_one _))

/-! ## Part IV: Uniform Right-Half-Plane `O_u(𝔖(N) N^{-2u})` Subdominance of `betaModel` -/

/-- **Uniform real-diagonal upper bound on `betaModel` across `u > 1 / 2`:**
for every `u > 1 / 2`, there exists `C_beta > 0` (independent of `N`) such that
`‖betaModel N u u‖ ≤ C_beta * 𝔖(N) * N^{-2u}` for every `N > 0`. In particular, at `u = 1 / 2 + η`
(`η > 0`), `‖betaModel N (1 / 2 + η) (1 / 2 + η)‖ = O_η(𝔖(N) N^{-(1 + 2 η)})`, which is strictly
subdominant to the `Θ_η((1 + log(2 M)) (2 M)^{-(1 + η)})` off-diagonal scale. -/
theorem norm_betaModel_real_le {u : ℝ} (hu : (1 / 2 : ℝ) < u) :
    ∃ C_beta : ℝ, 0 < C_beta ∧ ∀ {N : ℕ}, 0 < N →
      ‖betaModel N (u : ℂ) (u : ℂ)‖ ≤
        C_beta * singularSeries N * (N : ℝ) ^ (-(2 * u)) := by
  let w : ℂ := ((2 * u : ℝ) : ℂ)
  have hw : 1 < w.re := by simp [w]; linarith only [hu]
  have hdiv_sum : Summable (fun k : ℕ => (k.divisors.card : ℝ) * (k : ℝ) ^ (-w.re)) :=
    _root_.RHTower.summable_divisorCount_rpow hw
  let S_div : ℝ := ∑' k : ℕ, (k.divisors.card : ℝ) * (k : ℝ) ^ (-w.re)
  have hS_nn : 0 ≤ S_div := tsum_nonneg fun k =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  let C_beta : ℝ := S_div * ‖analyticSignedBeta (u : ℂ) (u : ℂ)‖ + 1
  refine ⟨C_beta, by dsimp only [C_beta]; positivity, ?_⟩
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS_pos : 0 < singularSeries N := singularSeries_pos N
  have hw_uu : 1 < (((u : ℂ) + (u : ℂ))).re := by simp; linarith only [hu]
  have hsc := congrArg norm (scaled_betaModel_of_one_lt_re hN hw_uu)
  have hre2u : (((u : ℂ) + (u : ℂ))).re = 2 * u := by simp; ring
  have h2u_eq : ((u : ℂ) + (u : ℂ)) = w := by dsimp only [w]; push_cast; ring
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, hre2u, h2u_eq] at hsc
  have hd := densitySeries_kernel hN.ne' hw
  have hterm_le : ∀ k : ℕ,
      ‖LSeries.term (fun k => (singularSeries (k * N) : ℂ)) w k‖ ≤
        singularSeries N * ((k.divisors.card : ℝ) * (k : ℝ) ^ (-w.re)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [LSeries.term_of_ne_zero hk.ne', norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos hk, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg k),
        singularSeries_mul_eq hN.ne' hk.ne', abs_mul, abs_of_pos hS_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (abs_dilationCoeff_le N k)
          (Real.rpow_nonneg (Nat.cast_nonneg k) _))
        hS_pos.le
  have hnorm_sum : Summable (fun k : ℕ =>
      ‖LSeries.term (fun k => (singularSeries (k * N) : ℂ)) w k‖) :=
    (hdiv_sum.mul_left (singularSeries N)).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hdens_le : ‖(singularSeries N : ℂ) * riemannZeta w * densityEuler N w‖ ≤
      singularSeries N * S_div := by
    rw [← hd.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((Summable.tsum_le_tsum hterm_le hnorm_sum
        (hdiv_sum.mul_left (singularSeries N))).trans_eq tsum_mul_left)
  have hprod_le : (N : ℝ) ^ (2 * u) * ‖betaModel N (u : ℂ) (u : ℂ)‖ ≤
      C_beta * singularSeries N := by
    rw [hsc, norm_mul]
    calc
      ‖(singularSeries N : ℂ) * riemannZeta w * densityEuler N w‖ *
          ‖analyticSignedBeta (u : ℂ) (u : ℂ)‖
        ≤ (singularSeries N * S_div) * ‖analyticSignedBeta (u : ℂ) (u : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hdens_le (norm_nonneg _)
      _ ≤ C_beta * singularSeries N := by
          dsimp only [C_beta]
          nlinarith only [hS_pos]
  have hcancel : (N : ℝ) ^ (2 * u) * (N : ℝ) ^ (-(2 * u)) = 1 := by
    rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
  have hm := mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hN_pos.le (-(2 * u)))
  calc
    ‖betaModel N (u : ℂ) (u : ℂ)‖
      = (N : ℝ) ^ (2 * u) * ‖betaModel N (u : ℂ) (u : ℂ)‖ * (N : ℝ) ^ (-(2 * u)) := by
        calc
          ‖betaModel N (u : ℂ) (u : ℂ)‖
            = ‖betaModel N (u : ℂ) (u : ℂ)‖ * ((N : ℝ) ^ (2 * u) * (N : ℝ) ^ (-(2 * u))) := by
              rw [hcancel, mul_one]
          _ = (N : ℝ) ^ (2 * u) * ‖betaModel N (u : ℂ) (u : ℂ)‖ * (N : ℝ) ^ (-(2 * u)) := by ring
    _ ≤ C_beta * singularSeries N * (N : ℝ) ^ (-(2 * u)) := hm

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_evenSaturationWitness_ge
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.norm_characterKernel_sub_diagonalSeries_twentyNineHalves_ge
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_even_damped_right_edge_lower_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_even_undamped_right_edge_lower_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.norm_betaModel_real_le
