import GaloisForLFunctions.goldbach.OddCharacters.ChiralPolarization

/-!
# Odd-Modulus Operator-Norm Saturation and the `2`-Adic Parity Gate

Both `unconditional_residual_contour_integral` and `chiral_goldbach_polarization` hold
unconditionally for every modulus `N = k + 2 ≥ 4` — odd as well as even — with
`LiLiu.singularSeries N = 2 C₂ ∏_{p ∣ N, p > 2} (p - 1) / (p - 2) ≥ 2 C₂ > 0`.

This module establishes the exact `2`-adic parity obstruction and operator-norm saturation law on
odd moduli:

1. **Even prime-power support and `O((log N)² / N)` odd-target correlation decay
   (`even_vonMangoldt_ne_zero_imp_pow_two`, `correlation_odd_le_two_mul_log_sq_div`):**
   On any odd target `N ≥ 7`, every pair `(u, v)` with `u + v = N` has one even entry, which can
   carry nonzero von Mangoldt weight only at a power of two `2^e`. At most one power of two lies in
   `[N / 3, 2 N / 3]`, bounding `correlation φ N ≤ 2 (log N)² / N` for every `φ : TestWeight`.

2. **Exact identical vanishing along `N_r = 2^(r + 1) + 1` (`r ≥ 3`) and non-asymptotic
   `Θ(𝔖(N) N^{-2a})` operator-norm lower bound
   (`correlation_parityWitnessWeight_two_pow_succ_add_one`,
   `norm_unconditionalHardyOperator_two_pow_succ_add_one_ge`):**
   For a fixed left-chiral bump `parityWitnessProfile` supported in `(1 / 3, 4 / 9)`, the unique
   nearby power of two `2^r` satisfies `2^r / (2^(r + 1) + 1) ∈ (4 / 9, 1 / 2)`, forcing
   `correlation parityWitnessWeight (2^(r + 1) + 1) = 0` identically for every `r ≥ 3` and
   `‖unconditionalHardyOperator‖ ≥ c₀(a) * singularSeries (2^(r + 1) + 1) * (2^(r + 1) + 1)^{-2a}`.

3. **Effective all-large-odd-moduli `Θ(𝔖(N) N^{-2a})` lower bound and `2`-adic quotient gate
   (`norm_unconditionalHardyOperator_odd_ge_of_threshold`,
   `even_quotient_of_odd_modulus_odd_pair`):**
   Every odd modulus `N = k + 2 ≥ N₀` forces `‖unconditionalHardyOperator‖ ≥ c₁(a) 𝔖(N) N^{-2a}`,
   proving that no parity-blind bound on `unconditionalHardyOperator` can ever reach
   `o(𝔖(N) N^{-2a})`, and that odd prime-power pairs `k ± m = q N` populate only even quotient
   shells `2 ∣ q` when `N` is odd.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach.LiLiu
open BezoutValuationIncidence
open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-! ## Part I: Even von Mangoldt support and `O((log N)² / N)` correlation bound on odd targets -/

/-- An even natural number with nonzero von Mangoldt weight is a positive power of `2`. -/
theorem even_vonMangoldt_ne_zero_imp_pow_two {n : ℕ} (heven : 2 ∣ n) (hne : Λ n ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ n = 2 ^ e := by
  obtain ⟨p, e, hp, he, rfl⟩ :=
    (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two heven
  rcases (Nat.dvd_prime hp).mp h2p with h1 | rfl
  · omega
  · exact ⟨e, he, rfl⟩

private lemma unique_pow_two_in_central_third {N e₁ e₂ : ℕ} (hodd : Odd N)
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (h₁ : N ≤ 3 * 2 ^ e₁ ∧ 3 * 2 ^ e₁ ≤ 2 * N)
    (h₂ : N ≤ 3 * 2 ^ e₂ ∧ 3 * 2 ^ e₂ ≤ 2 * N) :
    e₁ = e₂ := by
  obtain ⟨m, rfl⟩ := hodd
  have hne₁ : 2 * m + 1 ≠ 3 * 2 ^ e₁ := by
    obtain ⟨d, rfl⟩ : ∃ d, e₁ = d + 1 := ⟨e₁ - 1, by omega⟩
    rw [pow_succ]
    omega
  have hne₂ : 2 * m + 1 ≠ 3 * 2 ^ e₂ := by
    obtain ⟨d, rfl⟩ : ∃ d, e₂ = d + 1 := ⟨e₂ - 1, by omega⟩
    rw [pow_succ]
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 * 2 ^ e₁ ≤ 2 ^ e₂ := by
      calc
        2 * 2 ^ e₁ = 2 ^ (e₁ + 1) := by rw [pow_succ']
        _ ≤ 2 ^ e₂ := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have hpow : 2 * 2 ^ e₂ ≤ 2 ^ e₁ := by
      calc
        2 * 2 ^ e₂ = 2 ^ (e₂ + 1) := by rw [pow_succ']
        _ ≤ 2 ^ e₁ := Nat.pow_le_pow_right (by norm_num) hgt
    omega

/-- **General odd-target correlation bound:** for every odd integer `N ≥ 7` and every
`φ : TestWeight`, at most one power of `2` lies in `[N / 3, 2 N / 3]`, leaving at most two nonzero
prime-power pairs `(2^e, N - 2^e)` and `(N - 2^e, 2^e)` and giving
`0 ≤ correlation φ N ≤ 2 * (log N)² / N`. -/
theorem correlation_odd_le_two_mul_log_sq_div (φ : TestWeight) {N : ℕ}
    (hN : 7 ≤ N) (hodd : Odd N) :
    0 ≤ correlation φ N ∧ correlation φ N ≤ 2 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let term (p : ℕ × ℕ) : ℝ :=
    if p.1.Coprime N then coefficient φ N p.1 * coefficient φ N p.2 else 0
  have hterm_nn : ∀ p : ℕ × ℕ, 0 ≤ term p := by
    intro p
    dsimp only [term]
    split_ifs
    · unfold coefficient
      have hv1 := (φ.values ((p.1 : ℝ) / (N : ℝ))).1
      have hv2 := (φ.values ((p.2 : ℝ) / (N : ℝ))).1
      exact mul_nonneg (mul_nonneg vonMangoldt_nonneg hv1) (mul_nonneg vonMangoldt_nonneg hv2)
    · exact le_rfl
  have hcorr_nn : 0 ≤ correlation φ N := by
    unfold correlation
    exact div_nonneg (Finset.sum_nonneg fun p _ => hterm_nn p) hNr_pos.le
  refine ⟨hcorr_nn, ?_⟩
  unfold correlation
  refine div_le_div_of_nonneg_right ?_ hNr_pos.le
  let S := (antidiagonal N).filter (fun p => term p ≠ 0)
  have hsum_eq : (∑ p ∈ antidiagonal N, term p) = ∑ p ∈ S, term p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
  rw [hsum_eq]
  have hterm_le : ∀ p ∈ antidiagonal N, term p ≤ (Real.log (N : ℝ)) ^ 2 := by
    intro p hp
    have hsum_p : p.1 + p.2 = N := mem_antidiagonal.mp hp
    dsimp only [term]
    split_ifs
    · by_cases hp0 : p.1 = 0 ∨ p.2 = 0
      · rcases hp0 with hp1 | hp2
        · simp [coefficient, hp1]; positivity
        · simp [coefficient, hp2]; positivity
      · have hp0' : p.1 ≠ 0 ∧ p.2 ≠ 0 := not_or.mp hp0
        have hp1_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0'.1
        have hp2_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero hp0'.2
        have h1_le : Λ p.1 ≤ Real.log (N : ℝ) :=
          vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hp1_pos) (by exact_mod_cast (show p.1 ≤ N by omega)))
        have h2_le : Λ p.2 ≤ Real.log (N : ℝ) :=
          vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hp2_pos) (by exact_mod_cast (show p.2 ≤ N by omega)))
        have hc1 : coefficient φ N p.1 ≤ Real.log (N : ℝ) := by
          unfold coefficient
          calc
            Λ p.1 * φ ((p.1 : ℝ) / (N : ℝ)) ≤ Λ p.1 * 1 :=
              mul_le_mul_of_nonneg_left (φ.values _).2 vonMangoldt_nonneg
            _ ≤ Real.log (N : ℝ) := by linarith only [h1_le]
        have hc2 : coefficient φ N p.2 ≤ Real.log (N : ℝ) := by
          unfold coefficient
          calc
            Λ p.2 * φ ((p.2 : ℝ) / (N : ℝ)) ≤ Λ p.2 * 1 :=
              mul_le_mul_of_nonneg_left (φ.values _).2 vonMangoldt_nonneg
            _ ≤ Real.log (N : ℝ) := by linarith only [h2_le]
        have hc1_nn : 0 ≤ coefficient φ N p.1 :=
          mul_nonneg vonMangoldt_nonneg (φ.values _).1
        have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
        calc
          coefficient φ N p.1 * coefficient φ N p.2
            ≤ Real.log (N : ℝ) * Real.log (N : ℝ) := mul_le_mul hc1 hc2 (mul_nonneg vonMangoldt_nonneg (φ.values _).1) hlog_nn
          _ = (Real.log (N : ℝ)) ^ 2 := (sq _).symm
    · positivity
  -- Prove `S.card ≤ 2`.
  have hcard_le : S.card ≤ 2 := by
    by_cases hS : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hS
      have hextract : ∀ p ∈ S, ∃ e : ℕ, 1 ≤ e ∧
          (N ≤ 3 * 2 ^ e ∧ 3 * 2 ^ e ≤ 2 * N) ∧ (p.1 = 2 ^ e ∨ p.2 = 2 ^ e) := by
        intro p hp
        obtain ⟨hp_anti, hp_ne⟩ := Finset.mem_filter.mp hp
        have hp_sum : p.1 + p.2 = N := mem_antidiagonal.mp hp_anti
        dsimp only [term] at hp_ne
        by_cases hcop : p.1.Coprime N
        · rw [if_pos hcop] at hp_ne
          unfold coefficient at hp_ne
          have hΛ1 : Λ p.1 ≠ 0 := fun h0 => hp_ne (by simp [h0])
          have hφ1 : φ ((p.1 : ℝ) / (N : ℝ)) ≠ 0 := fun h0 => hp_ne (by simp [h0])
          have hΛ2 : Λ p.2 ≠ 0 := fun h0 => hp_ne (by simp [h0])
          have hφ2 : φ ((p.2 : ℝ) / (N : ℝ)) ≠ 0 := fun h0 => hp_ne (by simp [h0])
          have hsupp1 := φ.supported hφ1
          have hsupp2 := φ.supported hφ2
          have hbounds1 : N ≤ 3 * p.1 ∧ 3 * p.1 ≤ 2 * N := by
            have hlo := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hNr_pos).mp hsupp1.1
            have hhi := (div_le_div_iff₀ hNr_pos (by norm_num : (0 : ℝ) < 3)).mp hsupp1.2
            have hlo_nat : N ≤ 3 * p.1 := by
              have : (N : ℝ) ≤ ((3 * p.1 : ℕ) : ℝ) := by push_cast; linarith only [hlo]
              exact Nat.cast_le.mp this
            have hhi_nat : 3 * p.1 ≤ 2 * N := by
              have : ((3 * p.1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith only [hhi]
              exact Nat.cast_le.mp this
            exact ⟨hlo_nat, hhi_nat⟩
          have hbounds2 : N ≤ 3 * p.2 ∧ 3 * p.2 ≤ 2 * N := by
            have hlo := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hNr_pos).mp hsupp2.1
            have hhi := (div_le_div_iff₀ hNr_pos (by norm_num : (0 : ℝ) < 3)).mp hsupp2.2
            have hlo_nat : N ≤ 3 * p.2 := by
              have : (N : ℝ) ≤ ((3 * p.2 : ℕ) : ℝ) := by push_cast; linarith only [hlo]
              exact Nat.cast_le.mp this
            have hhi_nat : 3 * p.2 ≤ 2 * N := by
              have : ((3 * p.2 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith only [hhi]
              exact Nat.cast_le.mp this
            exact ⟨hlo_nat, hhi_nat⟩
          obtain ⟨m, hmN⟩ := hodd
          have heven12 : 2 ∣ p.1 ∨ 2 ∣ p.2 := by omega
          rcases heven12 with h21 | h22
          · obtain ⟨e, he1, heq⟩ := even_vonMangoldt_ne_zero_imp_pow_two h21 hΛ1
            rw [heq] at hbounds1
            exact ⟨e, he1, hbounds1, Or.inl heq⟩
          · obtain ⟨e, he1, heq⟩ := even_vonMangoldt_ne_zero_imp_pow_two h22 hΛ2
            rw [heq] at hbounds2
            exact ⟨e, he1, hbounds2, Or.inr heq⟩
        · rw [if_neg hcop] at hp_ne
          exact absurd rfl hp_ne
      obtain ⟨e₀, he₀, hb₀, _⟩ := hextract p₀ hp₀
      let pair₁ : ℕ × ℕ := (2 ^ e₀, N - 2 ^ e₀)
      let pair₂ : ℕ × ℕ := (N - 2 ^ e₀, 2 ^ e₀)
      have hsub_two : S ⊆ ({pair₁, pair₂} : Finset (ℕ × ℕ)) := by
        intro p hp
        obtain ⟨e, he, hb, hor⟩ := hextract p hp
        have hee : e = e₀ := unique_pow_two_in_central_third hodd he he₀ hb hb₀
        subst hee
        have hsum_p : p.1 + p.2 = N := mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hor with hp1 | hp2
        · left
          apply Prod.ext
          · exact hp1
          · dsimp only [pair₁]; omega
        · right
          apply Prod.ext
          · dsimp only [pair₂]; omega
          · exact hp2
      exact (Finset.card_le_card hsub_two).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      norm_num
  calc
    (∑ p ∈ S, term p)
      ≤ ∑ _p ∈ S, (Real.log (N : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun p hp => hterm_le p (Finset.mem_filter.mp hp).1
    _ = (S.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by simp
    _ ≤ 2 * (Real.log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg _)

/-! ## Part II: Exact identical vanishing on `2^(r + 1) + 1` and operator-norm saturation -/

/-- Canonical smooth bump centered at `7 / 18` with support `(1 / 3, 4 / 9) ⊂ (1 / 3, 1 / 2)`. -/
def parityWitnessBump : ContDiffBump (7 / 18 : ℝ) where
  rIn := 1 / 36
  rOut := 1 / 18
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma parityWitnessBump_support_sub :
    Function.support parityWitnessBump ⊆ Ioo (1 / 3 : ℝ) (4 / 9) := by
  rw [parityWitnessBump.support_eq]
  intro u hu
  change dist u (7 / 18 : ℝ) < parityWitnessBump.rOut at hu
  rw [Real.dist_eq, abs_lt] at hu
  dsimp only [parityWitnessBump] at hu
  exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

/-- Canonical left-chiral profile supported in `(1 / 3, 4 / 9)`. -/
def parityWitnessProfile : CentralProfile where
  toFun := parityWitnessBump
  smooth := parityWitnessBump.contDiff
  values _ := ⟨parityWitnessBump.nonneg, parityWitnessBump.le_one⟩
  supported := fun _ hu =>
    have h := parityWitnessBump_support_sub hu
    ⟨h.1.le, h.2.le.trans (by norm_num)⟩

private lemma isLeftChiral_parityWitnessProfile : IsLeftChiral parityWitnessProfile :=
  fun _ hu =>
    have h := parityWitnessBump_support_sub hu
    ⟨h.1, h.2.trans (by norm_num)⟩

private lemma parityWitnessProfile_nonzero : ∃ x : ℝ, parityWitnessProfile x ≠ 0 :=
  ⟨7 / 18,
    (parityWitnessBump.pos_of_mem_ball (Metric.mem_ball_self parityWitnessBump.rOut_pos)).ne'⟩

/-- Symmetric split-lobe `TestWeight` supported in `(1 / 3, 4 / 9) ∪ (5 / 9, 2 / 3)`. -/
def parityWitnessWeight : TestWeight :=
  splitTestWeight parityWitnessProfile isLeftChiral_parityWitnessProfile
    parityWitnessProfile_nonzero

/-- **Exact identical vanishing of `correlation parityWitnessWeight (2^(r + 1) + 1)` (`r ≥ 3`):**
every power of `2` misses `(1 / 3, 4 / 9) ∪ (5 / 9, 2 / 3)` after division by `2^(r + 1) + 1`. -/
theorem correlation_parityWitnessWeight_two_pow_succ_add_one {r : ℕ} (hr : 3 ≤ r) :
    correlation parityWitnessWeight (2 ^ (r + 1) + 1) = 0 := by
  let N : ℕ := 2 ^ (r + 1) + 1
  have h2r_ge8 : 8 ≤ 2 ^ r := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  -- Show `parityWitnessWeight (2^e / N) = 0` for every `e : ℕ`.
  have hpow_vanish : ∀ e : ℕ, parityWitnessWeight ((2 ^ e : ℝ) / (N : ℝ)) = 0 := by
    intro e
    unfold parityWitnessWeight
    rw [splitTestWeight_apply]
    have h1 : parityWitnessProfile ((2 ^ e : ℝ) / (N : ℝ)) = 0 := by
      by_contra hne
      have hmem := parityWitnessBump_support_sub hne
      have hlo := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hNr_pos).mp hmem.1
      have hhi := (div_lt_div_iff₀ hNr_pos (by norm_num : (0 : ℝ) < 9)).mp hmem.2
      have hlo_nat : N < 3 * 2 ^ e := by
        have : (N : ℝ) < ((3 * 2 ^ e : ℕ) : ℝ) := by push_cast; linarith only [hlo]
        exact Nat.cast_lt.mp this
      have hhi_nat : 9 * 2 ^ e < 4 * N := by
        have : ((9 * 2 ^ e : ℕ) : ℝ) < ((4 * N : ℕ) : ℝ) := by push_cast; linarith only [hhi]
        exact Nat.cast_lt.mp this
      by_cases her : e < r
      · have hle : 2 ^ e * 2 ≤ 2 ^ r := by
          calc
            2 ^ e * 2 = 2 ^ (e + 1) := (pow_succ 2 e).symm
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) her
        have hN_eq : N = 2 * 2 ^ r + 1 := by dsimp only [N]; rw [pow_succ']
        omega
      · have hge : 2 ^ r ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (not_lt.mp her)
        have hN_eq : N = 2 * 2 ^ r + 1 := by dsimp only [N]; rw [pow_succ']
        omega
    have h2 : parityWitnessProfile (1 - (2 ^ e : ℝ) / (N : ℝ)) = 0 := by
      by_contra hne
      have hmem := parityWitnessBump_support_sub hne
      have hlo_u : (5 / 9 : ℝ) < (2 ^ e : ℝ) / (N : ℝ) := by linarith only [hmem.2]
      have hhi_u : (2 ^ e : ℝ) / (N : ℝ) < 2 / 3 := by linarith only [hmem.1]
      have hlo := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 9) hNr_pos).mp hlo_u
      have hhi := (div_lt_div_iff₀ hNr_pos (by norm_num : (0 : ℝ) < 3)).mp hhi_u
      have hlo_nat : 5 * N < 9 * 2 ^ e := by
        have : ((5 * N : ℕ) : ℝ) < ((9 * 2 ^ e : ℕ) : ℝ) := by push_cast; linarith only [hlo]
        exact Nat.cast_lt.mp this
      have hhi_nat : 3 * 2 ^ e < 2 * N := by
        have : ((3 * 2 ^ e : ℕ) : ℝ) < ((2 * N : ℕ) : ℝ) := by push_cast; linarith only [hhi]
        exact Nat.cast_lt.mp this
      by_cases her : e ≤ r
      · have hle : 2 ^ e ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) her
        have hN_eq : N = 2 * 2 ^ r + 1 := by dsimp only [N]; rw [pow_succ']
        omega
      · have hge : 2 * 2 ^ r ≤ 2 ^ e := by
          calc
            2 * 2 ^ r = 2 ^ (r + 1) := (pow_succ' 2 r).symm
            _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (not_le.mp her)
        have hN_eq : N = 2 * 2 ^ r + 1 := by dsimp only [N]; rw [pow_succ']
        omega
    rw [h1, h2, add_zero]
  unfold correlation
  have hsum : ∑ p ∈ antidiagonal N,
      (if p.1.Coprime N then
        coefficient parityWitnessWeight N p.1 * coefficient parityWitnessWeight N p.2
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    split_ifs
    · by_contra hne
      obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.mp hne
      unfold coefficient at hc1 hc2
      have hΛ1 : Λ p.1 ≠ 0 := (mul_ne_zero_iff.mp hc1).1
      have hφ1 : parityWitnessWeight ((p.1 : ℝ) / (N : ℝ)) ≠ 0 := (mul_ne_zero_iff.mp hc1).2
      have hΛ2 : Λ p.2 ≠ 0 := (mul_ne_zero_iff.mp hc2).1
      have hφ2 : parityWitnessWeight ((p.2 : ℝ) / (N : ℝ)) ≠ 0 := (mul_ne_zero_iff.mp hc2).2
      have hsum_p : p.1 + p.2 = 2 * 2 ^ r + 1 := by
        have h1 := mem_antidiagonal.mp hp
        dsimp only [N] at h1
        rwa [pow_succ'] at h1
      have heven : 2 ∣ p.1 ∨ 2 ∣ p.2 := by omega
      rcases heven with h21 | h22
      · obtain ⟨e, _, heq⟩ := even_vonMangoldt_ne_zero_imp_pow_two h21 hΛ1
        rw [heq, Nat.cast_pow, Nat.cast_ofNat] at hφ1
        exact hφ1 (hpow_vanish e)
      · obtain ⟨e, _, heq⟩ := even_vonMangoldt_ne_zero_imp_pow_two h22 hΛ2
        rw [heq, Nat.cast_pow, Nat.cast_ofNat] at hφ2
        exact hφ2 (hpow_vanish e)
    · rfl
  dsimp only [N] at hsum
  rw [hsum, zero_div]

/-- **Unconditional non-asymptotic `Θ(𝔖(N) N^{-2a})` lower bound on `‖unconditionalHardyOperator‖`**
along every odd Fermat-type modulus `N_r = 2^(r + 1) + 1` (`r ≥ 3`), with positive constant `c₀`
independent of `r`. -/
theorem norm_unconditionalHardyOperator_two_pow_succ_add_one_ge
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (r : ℕ) (_hr : 3 ≤ r),
      let k := 2 ^ (r + 1) - 1
      have hN : 4 ≤ k + 2 := by
        have : 16 ≤ 2 ^ (r + 1) := by
          calc
            16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      c₀ * singularSeries (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (-(2 * a)) ≤
        ‖unconditionalHardyOperator hN ha hab.le hb‖ := by
  obtain ⟨C, hC_nn, herr⟩ :=
    unconditional_goldbach_error_le_hardyOperator parityWitnessWeight ha hab hb
  let C' : ℝ := C + 1
  have hC'_pos : 0 < C' := by dsimp only [C']; positivity
  refine ⟨parityWitnessWeight.mass / C',
    div_pos parityWitnessWeight.mass_pos hC'_pos, ?_⟩
  intro r hr
  dsimp only
  let k : ℕ := 2 ^ (r + 1) - 1
  have h16 : 16 ≤ 2 ^ (r + 1) := by
    calc
      16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk_eq : k + 2 = 2 ^ (r + 1) + 1 := by dsimp only [k]; omega
  have hN : 4 ≤ k + 2 := by omega
  have h0 := herr k hN
  have hcorr0 : correlation parityWitnessWeight (k + 2) = 0 := by
    rw [hk_eq]
    exact correlation_parityWitnessWeight_two_pow_succ_add_one hr
  rw [hcorr0, zero_sub, abs_neg,
    abs_of_pos (mul_pos parityWitnessWeight.mass_pos (singularSeries_pos _))] at h0
  have hNr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) ^ (2 * a) := Real.rpow_pos_of_pos hNr_pos _
  have hC_le_C' :
      C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN ha hab.le hb‖ ≤
        C' * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN ha hab.le hb‖ := by
    dsimp only [C']
    have hnn : 0 ≤ ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN ha hab.le hb‖ :=
      mul_nonneg hpow_pos.le (norm_nonneg (unconditionalHardyOperator hN ha hab.le hb))
    linarith only [hnn]
  have hmain := h0.trans hC_le_C'
  have hden_pos : 0 < C' * ((k + 2 : ℕ) : ℝ) ^ (2 * a) := mul_pos hC'_pos hpow_pos
  rw [show (parityWitnessWeight.mass / C') * singularSeries (k + 2) *
        ((k + 2 : ℕ) : ℝ) ^ (-(2 * a)) =
      (parityWitnessWeight.mass * singularSeries (k + 2)) /
        (C' * ((k + 2 : ℕ) : ℝ) ^ (2 * a)) by
    rw [Real.rpow_neg hNr_pos.le]
    field_simp [hC'_pos.ne', hpow_pos.ne']]
  exact (div_le_iff₀ hden_pos).mpr (by linarith only [hmain])

/-! ## Part III: Effective all-large-odd-moduli saturation and the `2`-adic quotient gate -/

/-- **Effective all-large-odd-moduli `Θ(𝔖(N) N^{-2a})` lower bound:** there exist an explicit
threshold `N₀ ∈ ℕ` and constant `c₁ > 0` such that for every odd modulus `k + 2 ≥ N₀`,
`‖unconditionalHardyOperator‖ ≥ c₁ * singularSeries (k + 2) * (k + 2)^{-2a}`. -/
theorem norm_unconditionalHardyOperator_odd_ge_of_threshold
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ∃ (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (c₁ : ℝ), 0 < c₁ ∧
      ∀ {k : ℕ} (hk_ge : N₀ ≤ k + 2), Odd (k + 2) →
        c₁ * singularSeries (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (-(2 * a)) ≤
          ‖unconditionalHardyOperator (le_trans hN₀ hk_ge) ha hab.le hb‖ := by
  let φ := parityWitnessWeight
  obtain ⟨C, hC_nn, herr⟩ := unconditional_goldbach_error_le_hardyOperator φ ha hab hb
  let C' : ℝ := C + 1
  have hC'_pos : 0 < C' := by dsimp only [C']; positivity
  let μ : ℝ := φ.mass * twinPrimeConstant
  have hμ_pos : 0 < μ := mul_pos φ.mass_pos twinPrimeConstant_pos
  let N₀ : ℕ := max 7 (Nat.ceil ((32 / μ) ^ 2) + 1)
  have hN₀ : 4 ≤ N₀ := le_trans (by norm_num) (le_max_left 7 _)
  refine ⟨N₀, hN₀, φ.mass / (2 * C'), div_pos φ.mass_pos (by positivity), ?_⟩
  intro k hk_ge hodd
  have hk7 : 7 ≤ k + 2 := (le_max_left 7 _).trans hk_ge
  have hk_ceil : Nat.ceil ((32 / μ) ^ 2) + 1 ≤ k + 2 := (le_max_right 7 _).trans hk_ge
  have hN4 : 4 ≤ k + 2 := le_trans hN₀ hk_ge
  let N : ℕ := k + 2
  have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) := by dsimp only [N]; exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hNr_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hNr_ge1
  -- Elementary bound `2 * (log N)² / N ≤ 32 / √N ≤ μ ≤ (φ.mass / 2) * singularSeries N`.
  have hlog_quarter : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNr_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hNr_pos] at h1
    linarith only [h1]
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
    have hnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr_ge1
    calc
      (Real.log (N : ℝ)) ^ 2
        ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hlog_quarter 2
      _ = 16 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 16 * Real.sqrt (N : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNr_pos.le, Real.sqrt_eq_rpow]
          congr 2; norm_num
  have hsqrt_ge : 32 / μ ≤ Real.sqrt (N : ℝ) := by
    have hsq_ge : (32 / μ) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [N]; exact_mod_cast (show Nat.ceil ((32 / μ) ^ 2) ≤ k + 2 by omega))
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 32 / μ)]
    exact Real.sqrt_le_sqrt hsq_ge
  have hcorr_le_half : correlation φ N ≤ (φ.mass / 2) * singularSeries N := by
    have hodd_bd := (correlation_odd_le_two_mul_log_sq_div φ hk7 hodd).2
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr_pos
    have hdiv_sqrt : 2 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤ 32 / Real.sqrt (N : ℝ) := by
      calc
        2 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)
          ≤ 2 * (16 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hlog_sq]) hNr_pos.le
        _ = 32 * Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [Real.mul_self_sqrt hNr_pos.le]; ring
        _ = 32 / Real.sqrt (N : ℝ) := by
            field_simp [hsqrt_pos.ne']
    have h32_le_μ : 32 / Real.sqrt (N : ℝ) ≤ μ := by
      rw [div_le_iff₀ hsqrt_pos]
      have := (div_le_iff₀ hμ_pos).mp hsqrt_ge
      linarith only [this]
    have hμ_le_ss : μ ≤ (φ.mass / 2) * singularSeries N := by
      have hss := two_mul_twinPrimeConstant_le N
      have hmass_nn : 0 ≤ φ.mass := φ.mass_pos.le
      dsimp only [μ]
      nlinarith only [hss, hmass_nn]
    exact hodd_bd.trans (hdiv_sqrt.trans (h32_le_μ.trans hμ_le_ss))
  have hgap : (φ.mass / 2) * singularSeries N ≤ |correlation φ N - φ.mass * singularSeries N| := by
    have hdiff : (φ.mass / 2) * singularSeries N ≤ φ.mass * singularSeries N - correlation φ N := by
      linarith only [hcorr_le_half]
    exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have h0 := hgap.trans (herr k hN4)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (2 * a) := Real.rpow_pos_of_pos hNr_pos _
  have hC_le_C' :
      C * (N : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN4 ha hab.le hb‖ ≤
        C' * (N : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN4 ha hab.le hb‖ := by
    dsimp only [C']
    have hnn : 0 ≤ (N : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN4 ha hab.le hb‖ :=
      mul_nonneg hpow_pos.le (norm_nonneg (unconditionalHardyOperator hN4 ha hab.le hb))
    linarith only [hnn]
  have hmain := h0.trans hC_le_C'
  have hden_pos : 0 < 2 * C' * (N : ℝ) ^ (2 * a) := by positivity
  rw [show (φ.mass / (2 * C')) * singularSeries (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (-(2 * a)) =
      ((φ.mass / 2) * singularSeries N) / (C' * (N : ℝ) ^ (2 * a)) by
    dsimp only [N]
    rw [Real.rpow_neg hNr_pos.le]
    field_simp [hC'_pos.ne', hpow_pos.ne']
    rfl]
  exact (div_le_iff₀ (mul_pos hC'_pos hpow_pos)).mpr (by linarith only [hmain])

/-- **Exact `2`-adic quotient parity gate:** when `N` is odd, any pair of odd integers `(k, m)`
(such as odd prime powers `p^e, q^f`) satisfying `k + m = q * N` or `m - k = q * N` (`k ≤ m`)
forces the quotient shell `q` to be even (`Even q`), vacating all odd quotient shells `q` (in
particular the Goldbach shell `q = 1`). -/
theorem even_quotient_of_odd_modulus_odd_pair {N k m q : ℕ}
    (hN : Odd N) (hk : Odd k) (hm : Odd m)
    (hrel : k + m = q * N ∨ (k ≤ m ∧ m - k = q * N)) :
    Even q := by
  obtain ⟨n₀, rfl⟩ := hN
  obtain ⟨k₀, rfl⟩ := hk
  obtain ⟨m₀, rfl⟩ := hm
  by_contra hnot_even
  obtain ⟨q₀, rfl⟩ := Nat.not_even_iff_odd.mp hnot_even
  have hrhs : (2 * q₀ + 1) * (2 * n₀ + 1) = 2 * (2 * q₀ * n₀ + q₀ + n₀) + 1 := by ring
  rcases hrel with hsum | ⟨hle, hdiff⟩
  · rw [hrhs] at hsum
    omega
  · rw [hrhs] at hdiff
    omega

/-! ## Axiom audit -/

#print axioms even_vonMangoldt_ne_zero_imp_pow_two
#print axioms correlation_odd_le_two_mul_log_sq_div
#print axioms correlation_parityWitnessWeight_two_pow_succ_add_one
#print axioms norm_unconditionalHardyOperator_two_pow_succ_add_one_ge
#print axioms norm_unconditionalHardyOperator_odd_ge_of_threshold
#print axioms even_quotient_of_odd_modulus_odd_pair

end
end GaloisForLFunctions.Goldbach.OddCharacters
