import GaloisForLFunctions.ShortIntervalPrimesInProgressions.PrimesInShortProgressions

/-!
# Local Two-Unit CRT Dichotomy Modulo `2 q`, Simultaneous Sublinear Short-Interval and Modular Binary Goldbach, and the `2 q > H` Singleton Collapse

Combining two-unit Chinese Remainder Theorem decompositions modulo `2 q` with short-interval primes
in arithmetic progressions (`ShortIntervalPrimesInProgressions.eventually_exists_prime_short_interval_mod`)
establishes simultaneous sublinear Archimedean and arbitrary-modulus Binary Goldbach localization,
together with the exact `2 q > H` singleton-collapse boundary separating fixed-modulus short-interval
progressions from pointwise Binary Goldbach:

1. **Exact even-vs-odd two-unit CRT dichotomy modulo `2 q`
   (`even_eq_add_units_zmod`, `odd_not_eq_add_units_zmod_two_mul`):**
   For every `q ≥ 1` and `m : ℕ`, `2 m ∈ ZMod (2 * q)` decomposes as `u₁ + u₂` with `IsUnit u₁` and
   `IsUnit u₂`, whereas `2 m + 1 ∈ ZMod (2 * q)` admits no two-unit representation.

2. **Simultaneous sublinear short-interval and modular Binary Goldbach localization
   (`eventually_exists_goldbach_short_interval_and_mod_two_mul`):**
   Let `θ = ShortIntervalPrimesInProgressions.windowExponent ∈ (7 / 12, 1)`. For every fixed modulus
   `q ≥ 1`, every target even residue `2 m`, and every `β ∈ (θ², 1)`, eventually every short
   interval `(x, x + x^β]` contains a sum of two distinct odd primes `p₁ + p₂` (`5 ≤ p₂ < p₁`)
   satisfying `(p₁ + p₂) % (2 * q) = (2 * m) % (2 * q)`.

3. **Exact `H < 2 q` pointwise pinning, singleton window collapse, and sub-modulus residue vacuum
   (`eq_of_short_interval_and_mod_two_mul`, `filter_mod_short_interval_eq_singleton`,
   `card_missing_residue_classes_in_short_window_ge`):**
   Whenever `1 ≤ H < 2 q`, `N - 1 < K ≤ N - 1 + H` and `K ≡ N (mod 2 q)` uniquely force `K = N`;
   correspondingly, for any `p₁ < N`, the progression-restricted short window
   `{n ∈ Ioc (N - 1 - p₁) (N - 1 - p₁ + H) : (p₁ + n) % (2 q) = N % (2 q)}` collapses identically to
   the singleton `{N - p₁}`, erasing all short-interval averaging length `H`, while at least
   `M - H` residue classes modulo `M` miss `Ioc A (A + H)` completely.
-/

namespace GaloisForLFunctions.Goldbach.MajorArcs

open Finset Filter Topology GaloisForLFunctions.ShortIntervalPrimesInProgressions
open scoped Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact Even-vs-Odd Two-Unit CRT Dichotomy Modulo `2 q` -/

private lemma strip_prime_power {p : ℕ} (hp : p.Prime) :
    ∀ M : ℕ, 1 ≤ M → ∃ e Q : ℕ, M = p ^ e * Q ∧ 1 ≤ Q ∧ ¬ p ∣ Q := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM1
    by_cases hdvd : p ∣ M
    · obtain ⟨M', rfl⟩ := hdvd
      have hp2 := hp.two_le
      have hM'1 : 1 ≤ M' := by
        by_contra h0
        have hM'0 : M' = 0 := by omega
        subst hM'0
        omega
      have hM'_lt : M' < p * M' := by nlinarith
      obtain ⟨e', Q, hEq, hQ1, hndvd⟩ := ih M' hM'_lt hM'1
      refine ⟨e' + 1, Q, ?_, hQ1, hndvd⟩
      rw [hEq, pow_succ']
      ring
    · exact ⟨0, M, by simp, hM1, hdvd⟩

private lemma exists_coprime_pair_sum_even_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (m : ℕ) :
    ∃ a₁ a₂ : ℕ, Nat.Coprime a₁ (p ^ e) ∧ Nat.Coprime a₂ (p ^ e) ∧
      (a₁ + a₂) % (p ^ e) = (2 * m) % (p ^ e) := by
  have hp2 := hp.two_le
  have hpe_ge2 : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    refine ⟨1, 2 * m + 2 ^ e - 1, Nat.coprime_one_left _, ?_, ?_⟩
    · rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      have h2_dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      rcases h2_dvd with ⟨k, hk⟩
      intro hdvd
      rcases hdvd with ⟨l, hl⟩
      omega
    · have hsum : 1 + (2 * m + 2 ^ e - 1) = 2 * m + 2 ^ e := by omega
      rw [hsum, Nat.add_mod_right]
  · have hp3 : 3 ≤ p := by omega
    have hpe_ge3 : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow (by omega) p)
    by_cases hd1 : p ∣ (2 * m + p ^ e - 1)
    · have hnd2 : ¬ p ∣ (2 * m + p ^ e - 2) := by
        intro hd2
        have hdiff : (2 * m + p ^ e - 1) - (2 * m + p ^ e - 2) = 1 := by omega
        have hd_one : p ∣ 1 := hdiff ▸ Nat.dvd_sub hd1 hd2
        have hple1 := Nat.le_of_dvd one_pos hd_one
        omega
      refine ⟨2, 2 * m + p ^ e - 2, ?_, ?_, ?_⟩
      · rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have hple2 := Nat.le_of_dvd (by norm_num) hd
        omega
      · rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact hnd2
      · have hsum : 2 + (2 * m + p ^ e - 2) = 2 * m + p ^ e := by omega
        rw [hsum, Nat.add_mod_right]
    · refine ⟨1, 2 * m + p ^ e - 1, Nat.coprime_one_left _, ?_, ?_⟩
      · rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact hd1
      · have hsum : 1 + (2 * m + p ^ e - 1) = 2 * m + p ^ e := by omega
        rw [hsum, Nat.add_mod_right]

private lemma coprime_of_modEq_coprime {k a A : ℕ} (hk : Nat.ModEq A k a) (hcop : Nat.Coprime a A) :
    Nat.Coprime k A := by
  have hEq : k % A = a % A := hk
  unfold Nat.Coprime at hcop ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec, hEq, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hcop

private lemma exists_coprime_pair_sum_even_mod :
    ∀ M : ℕ, 1 ≤ M → ∀ m : ℕ,
      ∃ a₁ a₂ : ℕ, Nat.Coprime a₁ M ∧ Nat.Coprime a₂ M ∧ (a₁ + a₂) % M = (2 * m) % M := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM1 m
    by_cases hM_eq1 : M = 1
    · subst hM_eq1
      exact ⟨1, 1, Nat.coprime_one_right 1, Nat.coprime_one_right 1, by omega⟩
    · have hM2 : 2 ≤ M := by omega
      set p : ℕ := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ M := Nat.minFac_dvd M
      obtain ⟨e, Q, hEq, hQ1, hndvd⟩ := strip_prime_power hp M hM1
      have he1 : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hEq
        rw [← hEq] at hndvd
        exact hndvd hp_dvd
      by_cases hQ_eq1 : Q = 1
      · rw [hEq, hQ_eq1, mul_one]
        exact exists_coprime_pair_sum_even_prime_pow hp he1 m
      · have hQ2 : 2 ≤ Q := by omega
        have hpe_ge2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have hpe_lt : p ^ e < M := by
          rw [hEq]
          nlinarith
        have hQ_lt : Q < M := by
          rw [hEq]
          nlinarith
        have hcop_pe_Q : Nat.Coprime (p ^ e) Q :=
          Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hndvd)
        obtain ⟨a₁, a₂, hca₁, hca₂, hsum_a⟩ :=
          exists_coprime_pair_sum_even_prime_pow hp he1 m
        obtain ⟨b₁, b₂, hcb₁, hcb₂, hsum_b⟩ := ih Q hQ_lt hQ1 m
        obtain ⟨k₁, hk₁_pe, hk₁_Q⟩ := Nat.chineseRemainder hcop_pe_Q a₁ b₁
        obtain ⟨k₂, hk₂_pe, hk₂_Q⟩ := Nat.chineseRemainder hcop_pe_Q a₂ b₂
        have hck₁ : Nat.Coprime k₁ M := by
          rw [hEq]
          exact Nat.Coprime.mul_right
            (coprime_of_modEq_coprime hk₁_pe hca₁)
            (coprime_of_modEq_coprime hk₁_Q hcb₁)
        have hck₂ : Nat.Coprime k₂ M := by
          rw [hEq]
          exact Nat.Coprime.mul_right
            (coprime_of_modEq_coprime hk₂_pe hca₂)
            (coprime_of_modEq_coprime hk₂_Q hcb₂)
        have hmod_pe : Nat.ModEq (p ^ e) (k₁ + k₂) (2 * m) :=
          (hk₁_pe.add hk₂_pe).trans hsum_a
        have hmod_Q : Nat.ModEq Q (k₁ + k₂) (2 * m) :=
          (hk₁_Q.add hk₂_Q).trans hsum_b
        have hmod_M : Nat.ModEq M (k₁ + k₂) (2 * m) := by
          rw [hEq]
          exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_pe_Q).mp ⟨hmod_pe, hmod_Q⟩
        exact ⟨k₁, k₂, hck₁, hck₂, hmod_M⟩

/-- **Universal even-residue two-unit decomposition modulo `2 q`:**
for every `q ≥ 1` and every `m : ℕ`, `2 m ∈ ZMod (2 * q)` is a sum of two units in
`ZMod (2 * q)`. -/
theorem even_eq_add_units_zmod {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ∃ u₁ u₂ : ZMod (2 * q),
      IsUnit u₁ ∧ IsUnit u₂ ∧ u₁ + u₂ = ((2 * m : ℕ) : ZMod (2 * q)) := by
  obtain ⟨a₁, a₂, hc₁, hc₂, hmod⟩ := exists_coprime_pair_sum_even_mod (2 * q) (by omega) m
  refine ⟨(a₁ : ZMod (2 * q)), (a₂ : ZMod (2 * q)),
    (ZMod.isUnit_iff_coprime a₁ (2 * q)).mpr hc₁,
    (ZMod.isUnit_iff_coprime a₂ (2 * q)).mpr hc₂, ?_⟩
  rw [← Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff (a₁ + a₂) (2 * m) (2 * q)).mpr hmod

/-- **Odd-residue two-unit obstruction modulo `2 q`:**
no odd residue `2 m + 1 ∈ ZMod (2 * q)` (`q ≥ 1`) is a sum of two units in `ZMod (2 * q)`. -/
theorem odd_not_eq_add_units_zmod_two_mul {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ¬ ∃ u₁ u₂ : ZMod (2 * q),
      IsUnit u₁ ∧ IsUnit u₂ ∧ u₁ + u₂ = ((2 * m + 1 : ℕ) : ZMod (2 * q)) := by
  haveI : NeZero (2 * q) := ⟨by omega⟩
  rintro ⟨u₁, u₂, hu₁, hu₂, hsum⟩
  have hc₁ : Nat.Coprime u₁.val (2 * q) :=
    (ZMod.isUnit_iff_coprime u₁.val (2 * q)).mp (by rwa [ZMod.natCast_zmod_val])
  have hc₂ : Nat.Coprime u₂.val (2 * q) :=
    (ZMod.isUnit_iff_coprime u₂.val (2 * q)).mp (by rwa [ZMod.natCast_zmod_val])
  have ho₁ : u₁.val % 2 = 1 := by
    by_contra h
    have hd1 : 2 ∣ u₁.val := ⟨u₁.val / 2, by omega⟩
    have hd2 : 2 ∣ 2 * q := ⟨q, rfl⟩
    have hdg : 2 ∣ Nat.gcd u₁.val (2 * q) := Nat.dvd_gcd hd1 hd2
    rw [show Nat.gcd u₁.val (2 * q) = 1 from hc₁] at hdg
    omega
  have ho₂ : u₂.val % 2 = 1 := by
    by_contra h
    have hd1 : 2 ∣ u₂.val := ⟨u₂.val / 2, by omega⟩
    have hd2 : 2 ∣ 2 * q := ⟨q, rfl⟩
    have hdg : 2 ∣ Nat.gcd u₂.val (2 * q) := Nat.dvd_gcd hd1 hd2
    rw [show Nat.gcd u₂.val (2 * q) = 1 from hc₂] at hdg
    omega
  have hz_eq : ((u₁.val + u₂.val : ℕ) : ZMod (2 * q)) = ((2 * m + 1 : ℕ) : ZMod (2 * q)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum]
  have hmod : (u₁.val + u₂.val) % (2 * q) = (2 * m + 1) % (2 * q) :=
    (ZMod.natCast_eq_natCast_iff (u₁.val + u₂.val) (2 * m + 1) (2 * q)).mp hz_eq
  have hdvd2 : 2 ∣ 2 * q := ⟨q, rfl⟩
  have hmod2_lhs : ((u₁.val + u₂.val) % (2 * q)) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ hdvd2]
    omega
  have hmod2_rhs : ((2 * m + 1) % (2 * q)) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ hdvd2]
    omega
  omega

/-! ## §2. Simultaneous Sublinear Short-Interval and Modular Binary Goldbach Localization -/

/-- **Unconditional simultaneous sublinear short-interval and modular Binary Goldbach theorem:**
for every fixed modulus `q ≥ 1`, every even target residue `2 m`, and every `β ∈ (windowExponent², 1)`,
eventually every short interval `(x, x + x^β]` contains a sum of two distinct odd primes `p₁ + p₂`
(`5 ≤ p₂ < p₁`) with `(p₁ + p₂) % (2 * q) = (2 * m) % (2 * q)`. -/
theorem eventually_exists_goldbach_short_interval_and_mod_two_mul {q : ℕ} (hq : 0 < q)
    (m : ℕ) {β : ℝ} (hβ : windowExponent ^ 2 < β) (hβ1 : β < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p₁ p₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₂ ∧ p₂ < p₁ ∧
        (p₁ + p₂) % (2 * q) = (2 * m) % (2 * q) ∧
        x < ((p₁ + p₂ : ℕ) : ℝ) ∧ ((p₁ + p₂ : ℕ) : ℝ) ≤ x + x ^ β := by
  haveI : NeZero (2 * q) := ⟨by omega⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, hu_sum⟩ := even_eq_add_units_zmod hq m
  set θ : ℝ := windowExponent
  have hθ_gt : 7 / 12 < θ := seven_twelfths_lt_windowExponent
  have hθ1 : θ < 1 := windowExponent_lt_one
  have hθ0 : 0 < θ := by linarith
  have hθ_sq_lt : θ * θ < β := by simpa [θ, sq] using hβ
  obtain ⟨X₁, hX₁⟩ :=
    eventually_atTop.mp (eventually_exists_prime_short_interval_mod (q := 2 * q) hu₁)
  obtain ⟨X₂, hX₂⟩ :=
    eventually_atTop.mp (eventually_exists_prime_short_interval_mod (q := 2 * q) hu₂)
  have hev1 : ∀ᶠ x : ℝ in atTop, (8 : ℝ) ≤ x ^ (1 - θ) :=
    (tendsto_rpow_atTop (show 0 < 1 - θ by linarith)).eventually_ge_atTop 8
  have hev2 : ∀ᶠ x : ℝ in atTop, max X₂ 5 ≤ x ^ θ :=
    (tendsto_rpow_atTop hθ0).eventually_ge_atTop (max X₂ 5)
  have hev3 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (β - θ * θ) :=
    (tendsto_rpow_atTop (show 0 < β - θ * θ by linarith)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (max 16 (2 * max X₁ 6)), hev1, hev2, hev3] with
    x hx_base hx_1t hx_t hx_bt
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx_base
  have hx0 : 0 < x := by linarith
  have hX₁_half : max X₁ 6 ≤ x / 2 := by
    have h2 : 2 * max X₁ 6 ≤ x := (le_max_right _ _).trans hx_base
    linarith
  have h2xt_le : 2 * x ^ θ ≤ x / 4 := by
    have hmul : 8 * x ^ θ ≤ x ^ (1 - θ) * x ^ θ :=
      mul_le_mul_of_nonneg_right hx_1t (Real.rpow_nonneg hx0.le θ)
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  have h2xtt_le : 2 * x ^ (θ * θ) ≤ x ^ β := by
    have hmul : 2 * x ^ (θ * θ) ≤ x ^ (β - θ * θ) * x ^ (θ * θ) :=
      mul_le_mul_of_nonneg_right hx_bt (Real.rpow_nonneg hx0.le _)
    rw [← Real.rpow_add hx0, sub_add_cancel] at hmul
    exact hmul
  set z : ℝ := x - 2 * x ^ θ
  have hz_ge : 3 * x / 4 ≤ z := by linarith
  have hz_lt_x : z < x := by
    have hxt_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
    linarith
  have hz_X₁ : X₁ ≤ z := (le_max_left X₁ 6).trans (hX₁_half.trans (by linarith))
  obtain ⟨p₁, hp₁, hp₁_mod, hz_lt_p₁, hp₁_le_z⟩ := hX₁ z hz_X₁
  have hzt_lt : z ^ θ < x ^ θ := Real.rpow_lt_rpow (by linarith) hz_lt_x hθ0
  set y : ℝ := x - (p₁ : ℝ)
  have hy_gt : x ^ θ < y := by linarith
  have hy_lt : y < 2 * x ^ θ := by linarith
  have hy_X₂ : X₂ ≤ y := ((le_max_left X₂ 5).trans hx_t).trans hy_gt.le
  have hy_gt5 : 5 < y := lt_of_le_of_lt ((le_max_right X₂ 5).trans hx_t) hy_gt
  obtain ⟨p₂, hp₂, hp₂_mod, hy_lt_p₂, hp₂_le_y⟩ := hX₂ y hy_X₂
  have hyt_le : y ^ θ ≤ x ^ β := by
    have h2t_le : (2 : ℝ) ^ θ ≤ 2 := by
      calc
        (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
        _ = 2 := Real.rpow_one 2
    calc
      y ^ θ ≤ (2 * x ^ θ) ^ θ := Real.rpow_le_rpow (by linarith) hy_lt.le hθ0.le
      _ = (2 : ℝ) ^ θ * (x ^ θ) ^ θ :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le θ)
      _ = (2 : ℝ) ^ θ * x ^ (θ * θ) := by rw [← Real.rpow_mul hx0.le]
      _ ≤ 2 * x ^ (θ * θ) := mul_le_mul_of_nonneg_right h2t_le (Real.rpow_nonneg hx0.le _)
      _ ≤ x ^ β := h2xtt_le
  have hp₂_ge5 : 5 ≤ p₂ := by
    have hp5 : (5 : ℝ) < (p₂ : ℝ) := lt_of_lt_of_le hy_gt5 hy_lt_p₂.le
    have hp5_nat : 5 < p₂ := by exact_mod_cast hp5
    omega
  have hp₂_lt_p₁ : p₂ < p₁ := by
    have hyt_2xt : y ^ θ ≤ 2 * x ^ θ := by
      have hx1 : 1 ≤ x := by linarith
      have hxtt_le : x ^ (θ * θ) ≤ x ^ θ :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
      have h2t_le : (2 : ℝ) ^ θ ≤ 2 := by
        calc
          (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
          _ = 2 := Real.rpow_one 2
      calc
        y ^ θ ≤ (2 * x ^ θ) ^ θ := Real.rpow_le_rpow (by linarith) hy_lt.le hθ0.le
        _ = (2 : ℝ) ^ θ * x ^ (θ * θ) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le θ), ← Real.rpow_mul hx0.le]
        _ ≤ 2 * x ^ θ := mul_le_mul h2t_le hxtt_le (Real.rpow_nonneg hx0.le _) (by norm_num)
    have hlt_real : (p₂ : ℝ) < (p₁ : ℝ) := by linarith
    exact_mod_cast hlt_real
  have hmod_sum : (p₁ + p₂) % (2 * q) = (2 * m) % (2 * q) := by
    have hz_mod : ((p₁ + p₂ : ℕ) : ZMod (2 * q)) = ((2 * m : ℕ) : ZMod (2 * q)) := by
      rw [Nat.cast_add, hp₁_mod, hp₂_mod, hu_sum]
    exact (ZMod.natCast_eq_natCast_iff (p₁ + p₂) (2 * m) (2 * q)).mp hz_mod
  refine ⟨p₁, p₂, hp₁, hp₂, hp₂_ge5, hp₂_lt_p₁, hmod_sum, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-! ## §3. Exact `H < 2 q` Pointwise Pinning, Singleton Collapse, and Sub-Modulus Residue Vacuum -/

/-- **Exact `H < 2 q` pointwise pinning:**
if `1 ≤ H < 2 * q`, `1 ≤ N`, `N - 1 < K ≤ N - 1 + H`, and `K % (2 * q) = N % (2 * q)`, then
`K = N` identically. -/
theorem eq_of_short_interval_and_mod_two_mul {q N H K : ℕ}
    (_hq : 0 < q) (hN : 1 ≤ N) (_hH1 : 1 ≤ H) (hHq : H < 2 * q)
    (hlo : N - 1 < K) (hhi : K ≤ N - 1 + H) (hmod : K % (2 * q) = N % (2 * q)) :
    K = N := by
  have hNK : N ≤ K := by omega
  have hdiff_lt : K - N < 2 * q := by omega
  have h1 := Nat.div_add_mod K (2 * q)
  have h2 := Nat.div_add_mod N (2 * q)
  rw [hmod] at h1
  have hdvd : 2 * q ∣ (K - N) := ⟨K / (2 * q) - N / (2 * q), by
    rw [Nat.mul_sub_left_distrib]
    omega⟩
  by_contra hne
  have hpos : 0 < K - N := by omega
  have hge := Nat.le_of_dvd hpos hdvd
  omega

/-- **Exact singleton collapse of progression-restricted short windows (`1 ≤ H < 2 q`):**
for every `p₁ < N`, restricting the short complement window `Ioc (N - 1 - p₁) (N - 1 - p₁ + H)` to
`(p₁ + n) % (2 * q) = N % (2 * q)` collapses it identically to the singleton `{N - p₁}`. -/
theorem filter_mod_short_interval_eq_singleton {q N H p₁ : ℕ}
    (hq : 0 < q) (hH1 : 1 ≤ H) (hHq : H < 2 * q) (hp₁ : p₁ < N) :
    (Ioc (N - 1 - p₁) (N - 1 - p₁ + H)).filter
        (fun n => (p₁ + n) % (2 * q) = N % (2 * q)) =
      {N - p₁} := by
  ext n
  simp only [mem_filter, mem_Ioc, mem_singleton]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hmod⟩
    have hK := eq_of_short_interval_and_mod_two_mul hq (by omega : 1 ≤ N) hH1 hHq
      (K := p₁ + n) (by omega) (by omega) hmod
    omega
  · rintro rfl
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_sub_of_le hp₁.le]

/-- **Sub-modulus residue-class vacuum in short windows (`H ≤ M`):**
at least `M - H` residue classes in `range M` contain zero integers in `Ioc A (A + H)`. -/
theorem card_missing_residue_classes_in_short_window_ge {M A H : ℕ} (hHM : H ≤ M) :
    M - H ≤
      ((range M).filter (fun r => ∀ n ∈ Ioc A (A + H), n % M ≠ r)).card := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
    set P : ℕ → Prop := fun r => ∀ n ∈ Ioc A (A + H), n % M ≠ r
    have hpart := card_filter_add_card_filter_not (s := range M) P
    have hhit_sub : (range M).filter (fun r => ¬ P r) ⊆ (Ioc A (A + H)).image (· % M) := by
      intro r hr
      obtain ⟨_, hnotP⟩ := mem_filter.mp hr
      simp only [P, not_forall, not_ne_iff] at hnotP
      obtain ⟨n, hn, hmod⟩ := hnotP
      exact mem_image.mpr ⟨n, hn, hmod⟩
    have hhit_le : ((range M).filter (fun r => ¬ P r)).card ≤ H := by
      calc
        ((range M).filter (fun r => ¬ P r)).card
            ≤ ((Ioc A (A + H)).image (· % M)).card := card_le_card hhit_sub
        _ ≤ (Ioc A (A + H)).card := card_image_le
        _ = H := by rw [Nat.card_Ioc]; omega
    rw [card_range] at hpart
    change M - H ≤ ((range M).filter P).card
    omega

#print axioms even_eq_add_units_zmod
#print axioms odd_not_eq_add_units_zmod_two_mul
#print axioms eventually_exists_goldbach_short_interval_and_mod_two_mul
#print axioms eq_of_short_interval_and_mod_two_mul
#print axioms filter_mod_short_interval_eq_singleton
#print axioms card_missing_residue_classes_in_short_window_ge

end
end GaloisForLFunctions.Goldbach.MajorArcs
