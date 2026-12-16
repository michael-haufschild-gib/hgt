import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic

/-!
# Predecessor-Mark Type II Near-Slope Payment, CRT Gate, Masked Liouville Identity, and Slope Lattice

This module formalizes the finite Type II and determinant-lattice algebra for predecessor-marked
Goldbach sums `∑_{m, n} α(m) β(n) μ(T - m n) W(T - m n - 1)`:

1. **Complement-mark roughness collapse vs predecessor-mark odd-prime survival**
   (`complementMark_eq_zero_on_rough_support`, `predecessorMark_even_divisible_at_odd_prime`):
   every divisor mark `W(n) = ∑_{a ∈ A, a ∣ n} c(a)` whose labels `a > 1` have `a.minFac ≤ P_max`
   vanishes identically on rough support `n.minFac > P_max` (`n > 1`), whereas `2 ∣ (q - 1)` and
   `(q - 1).minFac = 2` for every odd prime `q > 2`.

2. **Type II Cauchy–covariance and diagonal / near-slope band payment**
   (`norm_sq_typeII_bilinear_le_covariance`, `sum_nearSlope_covariance_le`):
   `‖∑_{m, n} α_m β_n F(m, n)‖^2 ≤ #M ∑_{n₁, n₂} |C(n₁, n₂)|`, and the near-slope band
   `|(n₁ : ℤ) - (n₂ : ℤ)| ≤ H` contributes at most `C_K^2 (#M) (#N) (2 H + 1)`.

3. **Two-mark CRT compatibility gate, affine intercept coprimality, determinant, and masked Liouville**
   (`twoMark_crt_compatible_iff`, `predecessorMark_affine_intercept_coprime_and_det`,
   `moebius_pair_eq_sq_mul_liouville_prod`, `moebius_pair_unmasked_counterexamples`):
   - for `gcd(aᵢ, T - 1) = 1`, joint solvability of `aᵢ ∣ (T - 1 - nᵢ m)` (`i = 1, 2`) is equivalent
     to `gcd(n₁, a₁) = 1 ∧ gcd(n₂, a₂) = 1 ∧ gcd(a₁, a₂) ∣ (n₁ - n₂)`;
   - along `m = m₀ + lcm(a₁, a₂) v`, `Lᵢ(v) = Aᵢ - D nᵢ v` satisfies `gcd(|Lᵢ(v)|, aᵢ) = 1`
     (blocking common-cofactor pullout for `aᵢ ≥ 2`), affine determinant `D T (n₁ - n₂)`, and
     quadratic discriminant `D^2 T^2 (n₁ - n₂)^2`;
   - for all `u₁, u₂ ≥ 1` (including `gcd(u₁, u₂) > 1`),
     `μ(u₁) μ(u₂) = μ(u₁)^2 μ(u₂)^2 λ(u₁ u₂)`.

4. **Index-`T` reflected slope-lattice basis and `T`-divided determinant**
   (`reflectedSlopeLattice_basis_decomp`):
   for `T, u ≥ 1` with `gcd(u, T) = 1`, `T ∣ (v - ρ u)`, and `u ∣ (T + c' v)`, setting
   `w* = (T + c' v) / u` yields a `ℤ`-basis `((u, v), (c', w*))` of `{(q₁, q₂) : T ∣ (q₂ - ρ q₁)}`
   with `u w* - v c' = T` and `u q₂ - v q₁ = T z₂`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Complement-Mark Roughness Collapse vs Predecessor-Mark Prime Survival -/

/-- **Complement-Mark Roughness Support Collapse:**
if every mark divisor `a ∈ A` satisfies `1 < a` and `a.minFac ≤ Pmax`, then the divisor mark
`∑_{a ∈ A, a ∣ n} c(a)` vanishes identically on every rough integer `n > 1` with `Pmax < n.minFac`. -/
theorem complementMark_eq_zero_on_rough_support
    {A : Finset ℕ} {Pmax n : ℕ}
    (hA : ∀ a ∈ A, 1 < a ∧ a.minFac ≤ Pmax)
    (_hn1 : 1 < n) (hn_rough : Pmax < n.minFac) (c : ℕ → ℝ) :
    (∑ a ∈ A.filter (fun a => a ∣ n), c a) = 0 := by
  refine Finset.sum_eq_zero fun a ha => ?_
  rcases Finset.mem_filter.mp ha with ⟨haA, han⟩
  rcases hA a haA with ⟨ha1, ha_min⟩
  have hpr : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : a.minFac ∣ n := dvd_trans (Nat.minFac_dvd a) han
  have hle : n.minFac ≤ a.minFac := Nat.minFac_le_of_dvd hpr.two_le hdvd
  omega

/-- **Predecessor-Mark Odd-Prime Survival:**
for every odd prime `q > 2`, `2 ∣ (q - 1)` and `(q - 1).minFac = 2`. -/
theorem predecessorMark_even_divisible_at_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    2 ∣ (q - 1) ∧ (q - 1).minFac = 2 := by
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have h2dvd : 2 ∣ (q - 1) := by
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hle : (q - 1).minFac ≤ 2 := Nat.minFac_le_of_dvd (by norm_num) h2dvd
  have hge : 2 ≤ (q - 1).minFac := (Nat.minFac_prime (by omega)).two_le
  exact ⟨h2dvd, le_antisymm hle hge⟩

/-! ## §2. Type II Bilinear Cauchy–Covariance and Diagonal / Near-Slope Band Bound -/

private lemma sq_sum_le_card_mul_sum_sq_typeII {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
        2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (∑ _i ∈ s, ∑ j ∈ s, f j ^ 2) = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]
    ring
  linarith

private lemma norm_sq_sum_complex_real_mul {ι : Type*} (s : Finset ι) (β : ι → ℂ) (g : ι → ℝ) :
    ‖∑ n ∈ s, β n * (g n : ℂ)‖ ^ 2 =
      ∑ n₁ ∈ s, ∑ n₂ ∈ s, (β n₁ * star (β n₂)).re * (g n₁ * g n₂) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hsq, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  have hmul :
      (β n₁ * (g n₁ : ℂ)) * ((g n₂ : ℂ) * (starRingEnd ℂ) (β n₂)) =
        (β n₁ * star (β n₂)) * (((g n₁ * g n₂ : ℝ) : ℂ)) := by
    rw [Complex.star_def]
    push_cast
    ring
  rw [hmul]
  simp [Complex.mul_re]

/-- **Type II Bilinear Cauchy–Covariance Inequality:**
for bounded complex weights `‖α(m)‖ ≤ 1`, `‖β(n)‖ ≤ 1` and real kernel `F(m, n)`,
`‖∑_{m ∈ M} ∑_{n ∈ N} α(m) β(n) F(m, n)‖^2 ≤ (#M) ∑_{n₁, n₂ ∈ N} |∑_{m ∈ M} F(m, n₁) F(m, n₂)|`. -/
theorem norm_sq_typeII_bilinear_le_covariance
    (Mset Nset : Finset ℕ) {α β : ℕ → ℂ} (F : ℕ → ℕ → ℝ)
    (hα : ∀ m ∈ Mset, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ Nset, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ Mset, ∑ n ∈ Nset, α m * β n * (F m n : ℂ)‖ ^ 2 ≤
      (Mset.card : ℝ) *
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, |∑ m ∈ Mset, F m n₁ * F m n₂| := by
  have hstep1 :
      ‖∑ m ∈ Mset, ∑ n ∈ Nset, α m * β n * (F m n : ℂ)‖ ≤
        ∑ m ∈ Mset, ‖∑ n ∈ Nset, β n * (F m n : ℂ)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hfac : (∑ n ∈ Nset, α m * β n * (F m n : ℂ)) =
        α m * ∑ n ∈ Nset, β n * (F m n : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hfac, norm_mul]
    calc
      ‖α m‖ * ‖∑ n ∈ Nset, β n * (F m n : ℂ)‖
        ≤ 1 * ‖∑ n ∈ Nset, β n * (F m n : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (hα m hm) (norm_nonneg _)
      _ = _ := one_mul _
  have hstep2 :
      (∑ m ∈ Mset, ‖∑ n ∈ Nset, β n * (F m n : ℂ)‖) ^ 2 ≤
        (Mset.card : ℝ) * ∑ m ∈ Mset, ‖∑ n ∈ Nset, β n * (F m n : ℂ)‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq_typeII Mset _
  have hstep3 :
      (∑ m ∈ Mset, ‖∑ n ∈ Nset, β n * (F m n : ℂ)‖ ^ 2) ≤
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, |∑ m ∈ Mset, F m n₁ * F m n₂| := by
    simp_rw [norm_sq_sum_complex_real_mul]
    have hswap :
        (∑ m ∈ Mset, ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            (β n₁ * star (β n₂)).re * (F m n₁ * F m n₂)) =
          ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            (β n₁ * star (β n₂)).re * (∑ m ∈ Mset, F m n₁ * F m n₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
    have hre_le : |(β n₁ * star (β n₂)).re| ≤ 1 := by
      calc
        |(β n₁ * star (β n₂)).re| ≤ ‖β n₁ * star (β n₂)‖ := Complex.abs_re_le_norm _
        _ = ‖β n₁‖ * ‖β n₂‖ := by rw [norm_mul, norm_star]
        _ ≤ 1 * 1 := mul_le_mul (hβ n₁ hn₁) (hβ n₂ hn₂) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      (β n₁ * star (β n₂)).re * (∑ m ∈ Mset, F m n₁ * F m n₂)
        ≤ |(β n₁ * star (β n₂)).re * (∑ m ∈ Mset, F m n₁ * F m n₂)| := le_abs_self _
      _ = |(β n₁ * star (β n₂)).re| * |∑ m ∈ Mset, F m n₁ * F m n₂| := abs_mul _ _
      _ ≤ 1 * |∑ m ∈ Mset, F m n₁ * F m n₂| :=
          mul_le_mul_of_nonneg_right hre_le (abs_nonneg _)
      _ = |∑ m ∈ Mset, F m n₁ * F m n₂| := one_mul _
  exact (pow_le_pow_left₀ (norm_nonneg _) hstep1 2).trans
    (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg _)))

/-- **Diagonal and Near-Slope Type II Covariance Band Payment:**
if `|F(m, n)| ≤ C_K` (`C_K ≥ 0`) on `Mset × Nset`, then for every `H : ℕ`,
`∑_{(n₁, n₂) ∈ Nset^2, |n₁ - n₂| ≤ H} |∑_{m ∈ Mset} F(m, n₁) F(m, n₂)| ≤ C_K^2 (#Mset) (#Nset) (2 H + 1)`. -/
theorem sum_nearSlope_covariance_le
    (Mset Nset : Finset ℕ) (F : ℕ → ℕ → ℝ) {CK : ℝ} (hCK : 0 ≤ CK)
    (hF : ∀ m ∈ Mset, ∀ n ∈ Nset, |F m n| ≤ CK) (H : ℕ) :
    (∑ p ∈ (Nset ×ˢ Nset).filter (fun p : ℕ × ℕ => |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (H : ℤ)),
        |∑ m ∈ Mset, F m p.1 * F m p.2|) ≤
      CK ^ 2 * (Mset.card : ℝ) * (Nset.card : ℝ) * (2 * (H : ℝ) + 1) := by
  have hpt : ∀ p ∈ (Nset ×ˢ Nset).filter
      (fun p : ℕ × ℕ => |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (H : ℤ)),
      |∑ m ∈ Mset, F m p.1 * F m p.2| ≤ (Mset.card : ℝ) * CK ^ 2 := by
    intro p hp
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hn₁, hn₂⟩
    calc
      |∑ m ∈ Mset, F m p.1 * F m p.2|
        ≤ ∑ m ∈ Mset, |F m p.1 * F m p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Mset, CK ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hF m hm p.1 hn₁) (hF m hm p.2 hn₂) (abs_nonneg _) hCK
      _ = (Mset.card : ℝ) * CK ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_band :
      ((Nset ×ˢ Nset).filter
        (fun p : ℕ × ℕ => |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (H : ℤ))).card ≤
        Nset.card * (2 * H + 1) := by
    have hfiber :
        ((Nset ×ˢ Nset).filter
          (fun p : ℕ × ℕ => |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (H : ℤ))).card =
          ∑ n₁ ∈ Nset,
            (Nset.filter (fun n₂ : ℕ => |(n₁ : ℤ) - (n₂ : ℤ)| ≤ (H : ℤ))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2))
        ?_ ?_ (fun p _ => by cases p; rfl) (fun x _ => by cases x; rfl)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_prod, habs⟩
        rcases Finset.mem_product.mp hp_prod with ⟨h1, h2⟩
        exact Finset.mem_sigma.mpr ⟨h1, Finset.mem_filter.mpr ⟨h2, habs⟩⟩
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨h1, hx2⟩
        rcases Finset.mem_filter.mp hx2 with ⟨h2, habs⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, habs⟩
    rw [hfiber]
    have hrow : ∀ n₁ ∈ Nset,
        (Nset.filter (fun n₂ : ℕ => |(n₁ : ℤ) - (n₂ : ℤ)| ≤ (H : ℤ))).card ≤ 2 * H + 1 := by
      intro n₁ _
      let I_z : Finset ℤ := Finset.Icc ((n₁ : ℤ) - (H : ℤ)) ((n₁ : ℤ) + (H : ℤ))
      have hinj :
          (Nset.filter (fun n₂ : ℕ => |(n₁ : ℤ) - (n₂ : ℤ)| ≤ (H : ℤ))).card ≤ I_z.card := by
        rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))]
        refine Finset.card_le_card fun z hz => ?_
        rcases Finset.mem_image.mp hz with ⟨n₂, hn₂, rfl⟩
        have habs : |(n₁ : ℤ) - (n₂ : ℤ)| ≤ (H : ℤ) := (Finset.mem_filter.mp hn₂).2
        rcases abs_le.mp habs with ⟨hlo, hhi⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hIz : I_z.card = 2 * H + 1 := by
        dsimp only [I_z]
        rw [Int.card_Icc]
        omega
      exact hinj.trans hIz.le
    calc
      (∑ n₁ ∈ Nset, (Nset.filter (fun n₂ : ℕ => |(n₁ : ℤ) - (n₂ : ℤ)| ≤ (H : ℤ))).card)
        ≤ ∑ _n₁ ∈ Nset, (2 * H + 1) := Finset.sum_le_sum hrow
      _ = Nset.card * (2 * H + 1) := by rw [Finset.sum_const, smul_eq_mul]
  calc
    (∑ p ∈ (Nset ×ˢ Nset).filter (fun p : ℕ × ℕ => |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (H : ℤ)),
        |∑ m ∈ Mset, F m p.1 * F m p.2|)
      ≤ ∑ _p ∈ (Nset ×ˢ Nset).filter (fun p : ℕ × ℕ => |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (H : ℤ)),
          ((Mset.card : ℝ) * CK ^ 2) := Finset.sum_le_sum hpt
    _ = (((Nset ×ˢ Nset).filter
          (fun p : ℕ × ℕ => |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (H : ℤ))).card : ℝ) *
          ((Mset.card : ℝ) * CK ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nset.card * (2 * H + 1) : ℕ) : ℝ) * ((Mset.card : ℝ) * CK ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_band) (by positivity)
    _ = CK ^ 2 * (Mset.card : ℝ) * (Nset.card : ℝ) * (2 * (H : ℝ) + 1) := by push_cast; ring

/-! ## §3. Two-Mark CRT Compatibility Gate, Affine Determinant, and Masked Liouville Identity -/

private lemma int_dvd_of_coprime_mul_dvd {a g : ℕ} (hcop : Nat.Coprime a g) {x : ℤ}
    (hdvd : (g : ℤ) ∣ (a : ℤ) * x) : (g : ℤ) ∣ x := by
  have hbez := Nat.gcd_eq_gcd_ab a g
  rw [show Nat.gcd a g = 1 from hcop] at hbez
  push_cast at hbez
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k * Nat.gcdA a g + x * Nat.gcdB a g, ?_⟩
  calc
    x = 1 * x := (one_mul x).symm
    _ = ((a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g) * x := by rw [← hbez]
    _ = ((a : ℤ) * x) * Nat.gcdA a g + (g : ℤ) * (x * Nat.gcdB a g) := by ring
    _ = ((g : ℤ) * k) * Nat.gcdA a g + (g : ℤ) * (x * Nat.gcdB a g) := by rw [hk]
    _ = (g : ℤ) * (k * Nat.gcdA a g + x * Nat.gcdB a g) := by ring

/-- **Exact Two-Mark CRT Compatibility Gate:**
for `a₁, a₂ ≥ 1` and `T ≥ 2` with `gcd(a₁, T - 1) = gcd(a₂, T - 1) = 1`, joint solvability of
`a₁ ∣ ((T - 1) - n₁ m)` and `a₂ ∣ ((T - 1) - n₂ m)` over `m : ℤ` is equivalent to
`gcd(n₁, a₁) = 1 ∧ gcd(n₂, a₂) = 1 ∧ (gcd(a₁, a₂) : ℤ) ∣ (n₁ - n₂)`. -/
theorem twoMark_crt_compatible_iff
    {a₁ a₂ T : ℕ} (_ha₁ : 1 ≤ a₁) (_ha₂ : 1 ≤ a₂) (_hT : 2 ≤ T)
    (hcopT₁ : Nat.Coprime a₁ (T - 1)) (hcopT₂ : Nat.Coprime a₂ (T - 1))
    (n₁ n₂ : ℕ) :
    (∃ m : ℤ,
        (a₁ : ℤ) ∣ (((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * m) ∧
        (a₂ : ℤ) ∣ (((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * m)) ↔
      Nat.Coprime n₁ a₁ ∧ Nat.Coprime n₂ a₂ ∧
        (Nat.gcd a₁ a₂ : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := by
  let g : ℕ := Nat.gcd a₁ a₂
  have hg_a₁ : (g : ℤ) ∣ (a₁ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a₁ a₂)
  have hg_a₂ : (g : ℤ) ∣ (a₂ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a₁ a₂)
  constructor
  · rintro ⟨m, h1, h2⟩
    have hc1 : Nat.Coprime n₁ a₁ := by
      let d := Nat.gcd n₁ a₁
      have hd_n₁ : (d : ℤ) ∣ (n₁ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left n₁ a₁)
      have hd_a₁ : (d : ℤ) ∣ (a₁ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right n₁ a₁)
      have hd_T1 : (d : ℤ) ∣ ((T - 1 : ℕ) : ℤ) := by
        have hsum := dvd_add (dvd_trans hd_a₁ h1) (dvd_mul_of_dvd_left hd_n₁ m)
        rwa [sub_add_cancel] at hsum
      have hd_T1_nat : d ∣ (T - 1) := Int.natCast_dvd_natCast.mp hd_T1
      have hd_gcd : d ∣ Nat.gcd a₁ (T - 1) := Nat.dvd_gcd (Nat.gcd_dvd_right n₁ a₁) hd_T1_nat
      rw [show Nat.gcd a₁ (T - 1) = 1 from hcopT₁] at hd_gcd
      exact Nat.dvd_one.mp hd_gcd
    have hc2 : Nat.Coprime n₂ a₂ := by
      let d := Nat.gcd n₂ a₂
      have hd_n₂ : (d : ℤ) ∣ (n₂ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left n₂ a₂)
      have hd_a₂ : (d : ℤ) ∣ (a₂ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right n₂ a₂)
      have hd_T1 : (d : ℤ) ∣ ((T - 1 : ℕ) : ℤ) := by
        have hsum := dvd_add (dvd_trans hd_a₂ h2) (dvd_mul_of_dvd_left hd_n₂ m)
        rwa [sub_add_cancel] at hsum
      have hd_T1_nat : d ∣ (T - 1) := Int.natCast_dvd_natCast.mp hd_T1
      have hd_gcd : d ∣ Nat.gcd a₂ (T - 1) := Nat.dvd_gcd (Nat.gcd_dvd_right n₂ a₂) hd_T1_nat
      rw [show Nat.gcd a₂ (T - 1) = 1 from hcopT₂] at hd_gcd
      exact Nat.dvd_one.mp hd_gcd
    have hcop_mg : Nat.Coprime m.natAbs g := by
      let d := Nat.gcd m.natAbs g
      have hd_m : (d : ℤ) ∣ m := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left m.natAbs g)
      have hd_g : d ∣ g := Nat.gcd_dvd_right m.natAbs g
      have hd_a₁ : d ∣ a₁ := dvd_trans hd_g (Nat.gcd_dvd_left a₁ a₂)
      have hd_T1 : (d : ℤ) ∣ ((T - 1 : ℕ) : ℤ) := by
        have hsum := dvd_add (dvd_trans (Int.natCast_dvd_natCast.mpr hd_a₁) h1)
          (dvd_mul_of_dvd_right hd_m (n₁ : ℤ))
        rwa [sub_add_cancel] at hsum
      have hd_gcd : d ∣ Nat.gcd a₁ (T - 1) :=
        Nat.dvd_gcd hd_a₁ (Int.natCast_dvd_natCast.mp hd_T1)
      rw [show Nat.gcd a₁ (T - 1) = 1 from hcopT₁] at hd_gcd
      exact Nat.dvd_one.mp hd_gcd
    have hg_mul : (g : ℤ) ∣ m * ((n₁ : ℤ) - (n₂ : ℤ)) := by
      have hdiff := dvd_sub (dvd_trans hg_a₂ h2) (dvd_trans hg_a₁ h1)
      have hrew : (((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * m) - (((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * m) =
          m * ((n₁ : ℤ) - (n₂ : ℤ)) := by ring
      rwa [hrew] at hdiff
    have hg_diff : (g : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := by
      rcases Int.natAbs_eq m with hm_eq | hm_eq
      · rw [hm_eq] at hg_mul
        exact int_dvd_of_coprime_mul_dvd hcop_mg hg_mul
      · rw [hm_eq, neg_mul, dvd_neg] at hg_mul
        exact int_dvd_of_coprime_mul_dvd hcop_mg hg_mul
    exact ⟨hc1, hc2, hg_diff⟩
  · rintro ⟨hc1, hc2, hg_diff⟩
    let u₁ : ℤ := Nat.gcdA n₁ a₁
    let u₂ : ℤ := Nat.gcdA n₂ a₂
    have hu₁ : (a₁ : ℤ) ∣ (1 - (n₁ : ℤ) * u₁) := by
      have hb := Nat.gcd_eq_gcd_ab n₁ a₁
      rw [show Nat.gcd n₁ a₁ = 1 from hc1] at hb
      push_cast at hb
      exact ⟨Nat.gcdB n₁ a₁, by dsimp only [u₁]; linarith⟩
    have hu₂ : (a₂ : ℤ) ∣ (1 - (n₂ : ℤ) * u₂) := by
      have hb := Nat.gcd_eq_gcd_ab n₂ a₂
      rw [show Nat.gcd n₂ a₂ = 1 from hc2] at hb
      push_cast at hb
      exact ⟨Nat.gcdB n₂ a₂, by dsimp only [u₂]; linarith⟩
    let r₁ : ℤ := ((T - 1 : ℕ) : ℤ) * u₁
    let r₂ : ℤ := ((T - 1 : ℕ) : ℤ) * u₂
    have hr₁ : (a₁ : ℤ) ∣ (((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * r₁) := by
      have hrew : ((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * r₁ =
          ((T - 1 : ℕ) : ℤ) * (1 - (n₁ : ℤ) * u₁) := by dsimp only [r₁]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_right hu₁ _
    have hr₂ : (a₂ : ℤ) ∣ (((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * r₂) := by
      have hrew : ((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * r₂ =
          ((T - 1 : ℕ) : ℤ) * (1 - (n₂ : ℤ) * u₂) := by dsimp only [r₂]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_right hu₂ _
    have hg_prod_r : (g : ℤ) ∣ ((n₁ * n₂ : ℕ) : ℤ) * (r₁ - r₂) := by
      have h1 : (g : ℤ) ∣ (n₂ : ℤ) * (((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * r₁) :=
        dvd_mul_of_dvd_right (dvd_trans hg_a₁ hr₁) _
      have h2 : (g : ℤ) ∣ (n₁ : ℤ) * (((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * r₂) :=
        dvd_mul_of_dvd_right (dvd_trans hg_a₂ hr₂) _
      have h3 : (g : ℤ) ∣ ((T - 1 : ℕ) : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) :=
        dvd_mul_of_dvd_right hg_diff _
      have hcomb := dvd_sub (dvd_sub h2 h1) h3
      have hrew :
          (n₁ : ℤ) * (((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * r₂) -
              (n₂ : ℤ) * (((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * r₁) -
              ((T - 1 : ℕ) : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) =
            ((n₁ * n₂ : ℕ) : ℤ) * (r₁ - r₂) := by
        push_cast; ring
      rwa [hrew] at hcomb
    have hcop_n12_g : Nat.Coprime (n₁ * n₂) g :=
      (hc1.coprime_dvd_right (Nat.gcd_dvd_left a₁ a₂)).mul_left
        (hc2.coprime_dvd_right (Nat.gcd_dvd_right a₁ a₂))
    obtain ⟨q₀, hq₀⟩ := int_dvd_of_coprime_mul_dvd hcop_n12_g hg_prod_r
    let x : ℤ := Nat.gcdA a₁ a₂
    let y : ℤ := Nat.gcdB a₁ a₂
    have hbez_a : (g : ℤ) = (a₁ : ℤ) * x + (a₂ : ℤ) * y := by
      dsimp only [g, x, y]; exact Nat.gcd_eq_gcd_ab a₁ a₂
    let m : ℤ := r₁ - (a₁ : ℤ) * x * q₀
    have hm_eq2 : m = r₂ + (a₂ : ℤ) * y * q₀ := by
      have hr_diff : r₁ - r₂ = ((a₁ : ℤ) * x + (a₂ : ℤ) * y) * q₀ := by
        rw [← hbez_a]; exact hq₀
      dsimp only [m]
      linarith
    refine ⟨m, ?_, ?_⟩
    · have hrew : ((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * m =
          (((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * r₁) + (a₁ : ℤ) * ((n₁ : ℤ) * x * q₀) := by
        dsimp only [m]; ring
      rw [hrew]
      exact dvd_add hr₁ (dvd_mul_right (a₁ : ℤ) _)
    · have hrew : ((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * m =
          (((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * r₂) - (a₂ : ℤ) * ((n₂ : ℤ) * y * q₀) := by
        rw [hm_eq2]; ring
      rw [hrew]
      exact dvd_sub hr₂ (dvd_mul_right (a₂ : ℤ) _)

/-- **Predecessor-Mark Affine Intercept Coprimality, Affine Determinant, and Quadratic Discriminant:**
along `m = m₀ + D v` (`D = lcm(a₁, a₂)`), `Lᵢ(v) = Aᵢ - D nᵢ v` satisfies `aᵢ ∣ (Aᵢ - 1)`,
`gcd(|Lᵢ(v)|, aᵢ) = 1` (so `aᵢ ∤ Lᵢ(v)` for `aᵢ ≥ 2`), affine determinant `D T (n₁ - n₂)`, and
quadratic discriminant `D^2 T^2 (n₁ - n₂)^2`. -/
theorem predecessorMark_affine_intercept_coprime_and_det
    {a₁ a₂ T : ℕ} (hT : 1 ≤ T) {n₁ n₂ : ℕ} {m₀ : ℤ}
    (hm₁ : (a₁ : ℤ) ∣ (((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * m₀))
    (hm₂ : (a₂ : ℤ) ∣ (((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * m₀)) :
    let D : ℤ := (Nat.lcm a₁ a₂ : ℤ)
    let A₁ : ℤ := (T : ℤ) - (n₁ : ℤ) * m₀
    let A₂ : ℤ := (T : ℤ) - (n₂ : ℤ) * m₀
    (a₁ : ℤ) ∣ (A₁ - 1) ∧
    (a₂ : ℤ) ∣ (A₂ - 1) ∧
    (∀ v : ℤ, Nat.Coprime (A₁ - D * (n₁ : ℤ) * v).natAbs a₁ ∧
      Nat.Coprime (A₂ - D * (n₂ : ℤ) * v).natAbs a₂) ∧
    (2 ≤ a₁ → ∀ v : ℤ, ¬ ((a₁ : ℤ) ∣ (A₁ - D * (n₁ : ℤ) * v))) ∧
    (A₁ * (-D * (n₂ : ℤ)) - A₂ * (-D * (n₁ : ℤ)) =
      D * (T : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ))) ∧
    ((D * (A₁ * (n₂ : ℤ) + A₂ * (n₁ : ℤ))) ^ 2 -
        4 * (D ^ 2 * (n₁ : ℤ) * (n₂ : ℤ)) * (A₁ * A₂) =
      D ^ 2 * (T : ℤ) ^ 2 * ((n₁ : ℤ) - (n₂ : ℤ)) ^ 2) := by
  dsimp only
  let D : ℤ := (Nat.lcm a₁ a₂ : ℤ)
  let A₁ : ℤ := (T : ℤ) - (n₁ : ℤ) * m₀
  let A₂ : ℤ := (T : ℤ) - (n₂ : ℤ) * m₀
  have hT_cast : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := Nat.cast_sub hT
  have hA₁_mod : (a₁ : ℤ) ∣ (A₁ - 1) := by
    have hrew : A₁ - 1 = ((T - 1 : ℕ) : ℤ) - (n₁ : ℤ) * m₀ := by
      dsimp only [A₁]; rw [hT_cast]; ring
    rwa [hrew]
  have hA₂_mod : (a₂ : ℤ) ∣ (A₂ - 1) := by
    have hrew : A₂ - 1 = ((T - 1 : ℕ) : ℤ) - (n₂ : ℤ) * m₀ := by
      dsimp only [A₂]; rw [hT_cast]; ring
    rwa [hrew]
  have ha₁_D : (a₁ : ℤ) ∣ D := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left a₁ a₂)
  have ha₂_D : (a₂ : ℤ) ∣ D := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right a₁ a₂)
  have hL_cop : ∀ v : ℤ,
      Nat.Coprime (A₁ - D * (n₁ : ℤ) * v).natAbs a₁ ∧
        Nat.Coprime (A₂ - D * (n₂ : ℤ) * v).natAbs a₂ := by
    intro v
    constructor
    · let d := Nat.gcd (A₁ - D * (n₁ : ℤ) * v).natAbs a₁
      have hd_L : (d : ℤ) ∣ (A₁ - D * (n₁ : ℤ) * v) :=
        Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ a₁)
      have hd_a₁ : (d : ℤ) ∣ (a₁ : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ a₁)
      have hd_L1 : (d : ℤ) ∣ ((A₁ - D * (n₁ : ℤ) * v) - 1) := by
        have hrew : (A₁ - D * (n₁ : ℤ) * v) - 1 = (A₁ - 1) - D * ((n₁ : ℤ) * v) := by ring
        rw [hrew]
        exact dvd_sub (dvd_trans hd_a₁ hA₁_mod)
          (dvd_mul_of_dvd_left (dvd_trans hd_a₁ ha₁_D) _)
      have hd_1 : (d : ℤ) ∣ 1 := by
        have hdiff := dvd_sub hd_L hd_L1
        rwa [sub_sub_cancel] at hdiff
      exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd_1)
    · let d := Nat.gcd (A₂ - D * (n₂ : ℤ) * v).natAbs a₂
      have hd_L : (d : ℤ) ∣ (A₂ - D * (n₂ : ℤ) * v) :=
        Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ a₂)
      have hd_a₂ : (d : ℤ) ∣ (a₂ : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ a₂)
      have hd_L1 : (d : ℤ) ∣ ((A₂ - D * (n₂ : ℤ) * v) - 1) := by
        have hrew : (A₂ - D * (n₂ : ℤ) * v) - 1 = (A₂ - 1) - D * ((n₂ : ℤ) * v) := by ring
        rw [hrew]
        exact dvd_sub (dvd_trans hd_a₂ hA₂_mod)
          (dvd_mul_of_dvd_left (dvd_trans hd_a₂ ha₂_D) _)
      have hd_1 : (d : ℤ) ∣ 1 := by
        have hdiff := dvd_sub hd_L hd_L1
        rwa [sub_sub_cancel] at hdiff
      exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd_1)
  have hnot_dvd : 2 ≤ a₁ → ∀ v : ℤ, ¬ ((a₁ : ℤ) ∣ (A₁ - D * (n₁ : ℤ) * v)) := by
    intro ha₁2 v hdvd
    have hcop := (hL_cop v).1
    have hd_nat : a₁ ∣ (A₁ - D * (n₁ : ℤ) * v).natAbs := Int.ofNat_dvd_left.mp hdvd
    have hg_eq : Nat.gcd (A₁ - D * (n₁ : ℤ) * v).natAbs a₁ = a₁ :=
      Nat.gcd_eq_right hd_nat
    have ha₁_1 : a₁ = 1 := hg_eq.symm.trans hcop
    omega
  refine ⟨hA₁_mod, hA₂_mod, hL_cop, hnot_dvd, ?_, ?_⟩
  · ring
  · ring

/-- Total prime-factor count `Ω(n)` with multiplicity (`0` at `0` and `1`). -/
def totalPrimeOmega : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      have : (n + 2) / (n + 2).minFac < n + 2 :=
        Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt
      1 + totalPrimeOmega ((n + 2) / (n + 2).minFac)

/-- Integer-valued Liouville sign `λ(u) = (-1)^{Ω(u)}`. -/
def liouvilleSign (u : ℕ) : ℤ :=
  (-1 : ℤ) ^ totalPrimeOmega u

private lemma totalPrimeOmega_step {n : ℕ} (hn2 : 2 ≤ n) :
    totalPrimeOmega n = 1 + totalPrimeOmega (n / n.minFac) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [totalPrimeOmega]

private lemma totalPrimeOmega_mul :
    ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      totalPrimeOmega (a * b) = totalPrimeOmega a + totalPrimeOmega b := by
  suffices h : ∀ N : ℕ, ∀ {a b : ℕ}, a * b = N → 1 ≤ a → 1 ≤ b →
      totalPrimeOmega (a * b) = totalPrimeOmega a + totalPrimeOmega b by
    intro a b ha hb
    exact h (a * b) rfl ha hb
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro a b hab ha1 hb1
      rcases eq_or_lt_of_le ha1 with rfl | ha2
      · simp [totalPrimeOmega]
      rcases eq_or_lt_of_le hb1 with rfl | hb2
      · simp [totalPrimeOmega]
      have hab2 : 2 ≤ a * b := by nlinarith
      let q := (a * b).minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hq_ab : q ∣ a * b := Nat.minFac_dvd (a * b)
      rcases hq_pr.dvd_mul.mp hq_ab with hqa | hqb
      · have hamin : a.minFac = q := by
          apply le_antisymm
          · exact Nat.minFac_le_of_dvd hq_pr.two_le hqa
          · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
              (dvd_trans (Nat.minFac_dvd a) (dvd_mul_right a b))
        have hmul_a : q * (a / q) = a := Nat.mul_div_cancel' hqa
        have haq1 : 1 ≤ a / q := by
          by_contra h0
          have hz : a / q = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hmul_a; omega
        have hdiv_eq : (a * b) / q = (a / q) * b := by
          have : (a * b) = q * ((a / q) * b) := by
            calc
              a * b = (q * (a / q)) * b := by conv_lhs => rw [← hmul_a]
              _ = q * ((a / q) * b) := by ring
          rw [this, Nat.mul_div_cancel_left _ hq_pr.pos]
        have hlt_N : (a / q) * b < N := by
          rw [← hab, ← hdiv_eq]
          exact Nat.div_lt_self (by omega) hq_pr.one_lt
        rw [totalPrimeOmega_step hab2, show (a * b).minFac = q from rfl, hdiv_eq,
          ih ((a / q) * b) hlt_N rfl haq1 hb1,
          totalPrimeOmega_step ha2, hamin]
        omega
      · have hbmin : b.minFac = q := by
          apply le_antisymm
          · exact Nat.minFac_le_of_dvd hq_pr.two_le hqb
          · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
              (dvd_trans (Nat.minFac_dvd b) (dvd_mul_left b a))
        have hmul_b : q * (b / q) = b := Nat.mul_div_cancel' hqb
        have hbq1 : 1 ≤ b / q := by
          by_contra h0
          have hz : b / q = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hmul_b; omega
        have hdiv_eq : (a * b) / q = a * (b / q) := by
          have : (a * b) = q * (a * (b / q)) := by
            calc
              a * b = a * (q * (b / q)) := by conv_lhs => rw [← hmul_b]
              _ = q * (a * (b / q)) := by ring
          rw [this, Nat.mul_div_cancel_left _ hq_pr.pos]
        have hlt_N : a * (b / q) < N := by
          rw [← hab, ← hdiv_eq]
          exact Nat.div_lt_self (by omega) hq_pr.one_lt
        rw [totalPrimeOmega_step hab2, show (a * b).minFac = q from rfl, hdiv_eq,
          ih (a * (b / q)) hlt_N rfl ha1 hbq1,
          totalPrimeOmega_step hb2, hbmin]
        omega

private lemma moebius_eq_sq_mul_liouvilleSign :
    ∀ u : ℕ, 1 ≤ u → μ u = (μ u) ^ 2 * liouvilleSign u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
      intro hu1
      by_cases hsq : Squarefree u
      · rcases eq_or_lt_of_le hu1 with rfl | hu2
        · simp [liouvilleSign, totalPrimeOmega]
        let p := u.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpu : p ∣ u := Nat.minFac_dvd u
        let m := u / p
        have hmul : p * m = u := Nat.mul_div_cancel' hpu
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpu) hp.pos
        have hm_lt : m < u := Nat.div_lt_self (by omega) hp.one_lt
        have hsq_m : Squarefree m := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hmul]⟩
        have hnpm : ¬ p ∣ m := by
          intro hpm
          rcases hpm with ⟨w, hmw⟩
          exact hp.not_isUnit (hsq p ⟨w, by rw [← hmul, hmw]; ring⟩)
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
        have hμ_u : μ u = - μ m := by
          rw [← hmul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
        have hμ_sq1 : (μ u) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_mul]
          simp [mul_comm]
        have hμm_sq1 : (μ m) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_m, ← pow_mul]
          simp [mul_comm]
        have ih_m := ih m hm_lt hm1
        rw [hμm_sq1, one_mul] at ih_m
        rw [hμ_sq1, one_mul, hμ_u, ih_m]
        unfold liouvilleSign
        rw [totalPrimeOmega_step hu2, pow_add, pow_one, neg_one_mul]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        ring

/-- **Exact Squarefree-Masked Liouville Pair Factorization:**
for all `u₁, u₂ ≥ 1` (including non-coprime `gcd(u₁, u₂) > 1`),
`μ(u₁) μ(u₂) = μ(u₁)^2 μ(u₂)^2 λ(u₁ u₂)`. -/
theorem moebius_pair_eq_sq_mul_liouville_prod {u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) :
    μ u₁ * μ u₂ = (μ u₁) ^ 2 * (μ u₂) ^ 2 * liouvilleSign (u₁ * u₂) := by
  have h1 := moebius_eq_sq_mul_liouvilleSign u₁ hu₁
  have h2 := moebius_eq_sq_mul_liouvilleSign u₂ hu₂
  have hmul : liouvilleSign (u₁ * u₂) = liouvilleSign u₁ * liouvilleSign u₂ := by
    unfold liouvilleSign
    rw [totalPrimeOmega_mul hu₁ hu₂, pow_add]
  calc
    μ u₁ * μ u₂ = ((μ u₁) ^ 2 * liouvilleSign u₁) * ((μ u₂) ^ 2 * liouvilleSign u₂) := by
      conv_lhs => rw [h1, h2]
    _ = (μ u₁) ^ 2 * (μ u₂) ^ 2 * (liouvilleSign u₁ * liouvilleSign u₂) := by ring
    _ = (μ u₁) ^ 2 * (μ u₂) ^ 2 * liouvilleSign (u₁ * u₂) := by rw [← hmul]

/-- **Counterexamples to Unmasked Multiplicative Replacements (`μ(u₁ u₂)` and `λ(u₁ u₂)`):**
`μ(2) * μ(2) = 1 ≠ 0 = μ(2 * 2)` and `μ(4) * μ(1) = 0 ≠ 1 = liouvilleSign (4 * 1)`. -/
theorem moebius_pair_unmasked_counterexamples :
    (μ 2 * μ 2 = 1 ∧ μ (2 * 2) = 0 ∧ μ 2 * μ 2 ≠ μ (2 * 2)) ∧
    (μ 4 * μ 1 = 0 ∧ liouvilleSign (4 * 1) = 1 ∧ μ 4 * μ 1 ≠ liouvilleSign (4 * 1)) := by
  have hμ2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hμ4 : μ 4 = 0 := by
    refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq => ?_
    exact Nat.prime_two.not_isUnit (hsq 2 dvd_rfl)
  have hL4 : liouvilleSign (4 * 1) = 1 := by
    have hmin4 : (4 : ℕ).minFac = 2 :=
      le_antisymm (Nat.minFac_le_of_dvd (by norm_num) ⟨2, by ring⟩)
        (Nat.minFac_prime (by norm_num)).two_le
    have hmin2 : (2 : ℕ).minFac = 2 := Nat.Prime.minFac_eq Nat.prime_two
    unfold liouvilleSign
    rw [mul_one, totalPrimeOmega_step (by norm_num : 2 ≤ 4), hmin4,
      show 4 / 2 = 2 by norm_num, totalPrimeOmega_step (by norm_num : 2 ≤ 2), hmin2,
      show 2 / 2 = 1 by norm_num]
    simp [totalPrimeOmega]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hL4, ?_⟩⟩
  · rw [hμ2]; ring
  · exact hμ4
  · rw [hμ2, show 2 * 2 = 4 by ring, hμ4]; norm_num
  · rw [hμ4, zero_mul]
  · rw [hμ4, zero_mul, hL4]; norm_num

/-! ## §4. Index-`T` Reflected Slope-Lattice Basis and `T`-Divided Determinant -/

/-- **Index-`T` Reflected Slope-Lattice Basis and `T`-Divided Determinant:**
for `T ≥ 1`, `u ≥ 1` with `gcd(u, T) = 1`, `T ∣ (v - ρ u)`, and `u ∣ (T + c' v)`, setting
`w* = (T + c' v) / u` yields:
1. `u w* - v c' = T` and `T ∣ (w* - ρ c')`;
2. `T ∣ (q₂ - ρ q₁) ↔ ∃! z : ℤ × ℤ, q₁ = z.1 * u + z.2 * c' ∧ q₂ = z.1 * v + z.2 * w*`;
3. whenever `q₁ = z₁ u + z₂ c'` and `q₂ = z₁ v + z₂ w*`, `u q₂ - v q₁ = T z₂`. -/
theorem reflectedSlopeLattice_basis_decomp
    {T u : ℕ} (hT : 1 ≤ T) (hu : 1 ≤ u) (hcop_uT : Nat.Coprime u T)
    {ρ v c' : ℤ}
    (hslope : (T : ℤ) ∣ (v - ρ * (u : ℤ)))
    (hc' : (u : ℤ) ∣ ((T : ℤ) + c' * v)) :
    let wStar : ℤ := ((T : ℤ) + c' * v) / (u : ℤ)
    ((u : ℤ) * wStar - v * c' = (T : ℤ) ∧ (T : ℤ) ∣ (wStar - ρ * c')) ∧
    (∀ q₁ q₂ : ℤ,
      ((T : ℤ) ∣ (q₂ - ρ * q₁) ↔
        ∃! z : ℤ × ℤ,
          q₁ = z.1 * (u : ℤ) + z.2 * c' ∧ q₂ = z.1 * v + z.2 * wStar)) ∧
    (∀ q₁ q₂ z₁ z₂ : ℤ,
      q₁ = z₁ * (u : ℤ) + z₂ * c' → q₂ = z₁ * v + z₂ * wStar →
        (u : ℤ) * q₂ - v * q₁ = (T : ℤ) * z₂) := by
  dsimp only
  let wStar : ℤ := ((T : ℤ) + c' * v) / (u : ℤ)
  have hu_ne : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have hT_ne : (T : ℤ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  have huw : (u : ℤ) * wStar = (T : ℤ) + c' * v := Int.mul_ediv_cancel' hc'
  have hdet : (u : ℤ) * wStar - v * c' = (T : ℤ) := by linarith
  have hslope_star : (T : ℤ) ∣ (wStar - ρ * c') := by
    have hu_mul : (T : ℤ) ∣ (u : ℤ) * (wStar - ρ * c') := by
      have hrew : (u : ℤ) * (wStar - ρ * c') = (T : ℤ) + c' * (v - ρ * (u : ℤ)) := by
        linarith [huw]
      rw [hrew]
      exact dvd_add (dvd_refl (T : ℤ)) (dvd_mul_of_dvd_right hslope c')
    exact int_dvd_of_coprime_mul_dvd hcop_uT hu_mul
  have hdet_formula : ∀ q₁ q₂ z₁ z₂ : ℤ,
      q₁ = z₁ * (u : ℤ) + z₂ * c' → q₂ = z₁ * v + z₂ * wStar →
        (u : ℤ) * q₂ - v * q₁ = (T : ℤ) * z₂ := by
    intro q₁ q₂ z₁ z₂ hq₁ hq₂
    rw [hq₁, hq₂]
    calc
      (u : ℤ) * (z₁ * v + z₂ * wStar) - v * (z₁ * (u : ℤ) + z₂ * c')
        = ((u : ℤ) * wStar - v * c') * z₂ := by ring
      _ = (T : ℤ) * z₂ := by rw [hdet]
  have hcop_vu : Nat.Coprime v.natAbs u := by
    let d := Nat.gcd v.natAbs u
    have hd_v : (d : ℤ) ∣ v := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left v.natAbs u)
    have hd_u : d ∣ u := Nat.gcd_dvd_right v.natAbs u
    have hd_T : (d : ℤ) ∣ (T : ℤ) := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd_u) wStar)
        (dvd_mul_of_dvd_left hd_v c')
    have hd_gcd : d ∣ Nat.gcd u T := Nat.dvd_gcd hd_u (Int.natCast_dvd_natCast.mp hd_T)
    rw [show Nat.gcd u T = 1 from hcop_uT] at hd_gcd
    exact Nat.dvd_one.mp hd_gcd
  refine ⟨⟨hdet, hslope_star⟩, fun q₁ q₂ => ⟨?_, ?_⟩, hdet_formula⟩
  · intro hq_slope
    have hT_det : (T : ℤ) ∣ ((u : ℤ) * q₂ - v * q₁) := by
      have hrew : (u : ℤ) * q₂ - v * q₁ =
          (u : ℤ) * (q₂ - ρ * q₁) - q₁ * (v - ρ * (u : ℤ)) := by ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right hq_slope _) (dvd_mul_of_dvd_right hslope _)
    let z₂ : ℤ := ((u : ℤ) * q₂ - v * q₁) / (T : ℤ)
    have hTz₂ : (T : ℤ) * z₂ = (u : ℤ) * q₂ - v * q₁ := Int.mul_ediv_cancel' hT_det
    have hu_dvd_q1 : (u : ℤ) ∣ (q₁ - z₂ * c') := by
      have hv_mul : (u : ℤ) ∣ v * (q₁ - z₂ * c') := by
        refine ⟨q₂ - z₂ * wStar, ?_⟩
        have hvq : v * q₁ = (u : ℤ) * q₂ - (T : ℤ) * z₂ := by linarith [hTz₂]
        have hvc : v * c' = (u : ℤ) * wStar - (T : ℤ) := by linarith [hdet]
        calc
          v * (q₁ - z₂ * c')
            = v * q₁ - z₂ * (v * c') := by ring
          _ = ((u : ℤ) * q₂ - (T : ℤ) * z₂) - z₂ * ((u : ℤ) * wStar - (T : ℤ)) := by
              rw [hvq, hvc]
          _ = (u : ℤ) * (q₂ - z₂ * wStar) := by ring
      rcases Int.natAbs_eq v with hv_eq | hv_eq
      · rw [hv_eq] at hv_mul
        exact int_dvd_of_coprime_mul_dvd hcop_vu hv_mul
      · rw [hv_eq, neg_mul, dvd_neg] at hv_mul
        exact int_dvd_of_coprime_mul_dvd hcop_vu hv_mul
    let z₁ : ℤ := (q₁ - z₂ * c') / (u : ℤ)
    have huz₁ : (u : ℤ) * z₁ = q₁ - z₂ * c' := Int.mul_ediv_cancel' hu_dvd_q1
    have hq₁_eq : q₁ = z₁ * (u : ℤ) + z₂ * c' := by linarith
    have hq₂_eq : q₂ = z₁ * v + z₂ * wStar := by
      have hu_q2 : (u : ℤ) * q₂ = (u : ℤ) * (z₁ * v + z₂ * wStar) := by
        calc
          (u : ℤ) * q₂ = v * q₁ + (T : ℤ) * z₂ := by linarith [hTz₂]
          _ = v * (z₁ * (u : ℤ) + z₂ * c') + ((u : ℤ) * wStar - v * c') * z₂ := by
              rw [hq₁_eq, ← hdet]
          _ = (u : ℤ) * (z₁ * v + z₂ * wStar) := by ring
      exact mul_left_cancel₀ hu_ne hu_q2
    refine ⟨(z₁, z₂), ⟨hq₁_eq, hq₂_eq⟩, ?_⟩
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    dsimp only at hy₁ hy₂ ⊢
    have hy_det := hdet_formula q₁ q₂ y₁ y₂ hy₁ hy₂
    have hz_det := hdet_formula q₁ q₂ z₁ z₂ hq₁_eq hq₂_eq
    have hy₂_eq : y₂ = z₂ := mul_left_cancel₀ hT_ne (hy_det.symm.trans hz_det)
    subst hy₂_eq
    have hy₁_eq : y₁ = z₁ := by
      have : (y₁ - z₁) * (u : ℤ) = 0 := by linarith [hy₁, hq₁_eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hu_ne)
    exact Prod.ext hy₁_eq rfl
  · rintro ⟨⟨z₁, z₂⟩, ⟨hq₁_eq, hq₂_eq⟩, _⟩
    dsimp only at hq₁_eq hq₂_eq
    have hrew : q₂ - ρ * q₁ = z₁ * (v - ρ * (u : ℤ)) + z₂ * (wStar - ρ * c') := by
      rw [hq₁_eq, hq₂_eq]; ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right hslope z₁) (dvd_mul_of_dvd_right hslope_star z₂)

end
end GaloisForLFunctions.Goldbach.Parity

#print axioms GaloisForLFunctions.Goldbach.Parity.complementMark_eq_zero_on_rough_support
#print axioms GaloisForLFunctions.Goldbach.Parity.predecessorMark_even_divisible_at_odd_prime
#print axioms GaloisForLFunctions.Goldbach.Parity.norm_sq_typeII_bilinear_le_covariance
#print axioms GaloisForLFunctions.Goldbach.Parity.sum_nearSlope_covariance_le
#print axioms GaloisForLFunctions.Goldbach.Parity.twoMark_crt_compatible_iff
#print axioms GaloisForLFunctions.Goldbach.Parity.predecessorMark_affine_intercept_coprime_and_det
#print axioms GaloisForLFunctions.Goldbach.Parity.moebius_pair_eq_sq_mul_liouville_prod
#print axioms GaloisForLFunctions.Goldbach.Parity.moebius_pair_unmasked_counterexamples
#print axioms GaloisForLFunctions.Goldbach.Parity.reflectedSlopeLattice_basis_decomp
