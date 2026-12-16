import GaloisForLFunctions.RHTower.Sieve.DivisorBound
import GaloisForLFunctions.RHTower.Sieve.DivisorSquareMoment
import GaloisForLFunctions.RHTower.Sieve.HarmonicLogBound

/-!
# Root-Summed Divisor Error Ledger and Step-Sensitive Coprime Affine Second Divisor Moment

This module resolves the root-summed divisor-multiplicity error ledger for reflected marked root
averages and establishes the sharp step-size boundary for coprime affine divisor convolutions:

1. **Obstructions to per-modulus multiplication and unrestricted large-step affine bounds**
   (`per_modulus_prime_power_multiplication_obstruction`,
   `unrestricted_coprime_step_divisor_obstruction`):
   - multiplying the maximum single-modulus proper-prime-power von Mangoldt sum by `Q` costs at
     least `Q log 2` once `Q ≥ T - 4` (`T ≥ 6`), via `q = T - 4` and `n = 4`;
   - along odd Bertrand-primorial products `B_k = ∏_{j < k} p_j`, `m_k = B_k + 2` and the even
     target `T_k = 2 B_k + 2` satisfy `gcd(m_k, T_k) = 1`, `⌊T_k / m_k⌋ = 1`, `T_k / m_k < 2`,
     `log T_k = O(k^2)`, and `∑_{1 ≤ h ≤ ⌊T_k / m_k⌋} τ(h) τ(T_k - m_k h) ≥ 2^k`, defeating
     `C (T / m) (1 + log T)^A` for every `C > 0` and `A : ℕ`.

2. **`Q`-uniform root-swapped proper prime-power bound**
   (`sum_root_properPrimePower_vonMangoldt_le`):
   swapping the root-divisibility sum `1 ≤ q ≤ Q, q ∣ |T - n|` inside bounds the total proper
   prime-power weight uniformly in `Q` by `2 · C_ε · max(T, X)^ε · √X · log X`.

3. **Shifted divisor convolution bound for Mellin tails** (`sum_shifted_divisor_mul_le`):
   `∑_{1 ≤ r ≤ X, r ≠ T} τ(r) τ(|T - r|) ≤ √(X (T + X)) · H_{max(T, X)}^3`.

4. **Target-unit deletion divisor error bounds**
   (`sum_divisor_targetUnitDeletion_le`, `sum_largePrimeFactors_targetUnitDeletion_le`):
   for `d ∣ T`, restricting to `d ∣ r` saves `τ(d)^2 / d`; summing over prime divisors `p ∣ T`
   with `p > Z` yields `≤ (8 log T / Z) √(X (T + X)) · H_{max(T, X)}^3`.

5. **Step-sensitive coprime affine second divisor moment and repeated-mark square-divisor tail**
   (`sum_coprimeAffine_divisor_sq_le`, `sum_repeatedMarkSquare_divisor_mul_le`):
   - for `gcd(m, T) = 1` and `N_max = T + m H`, `τ(n)^2 ≤ τ_4(n)` truncated to 3-factor subproducts
     `u^4 ≤ N_max^3` yields
     `∑_{1 ≤ h ≤ H, m h ≠ T} τ(|T - m h|)^2 ≤ 4 H H_{N_max}^3 + 4 N_max^(3/4) H_{N_max}^2`;
   - across any finite prime pool `𝒫 ⊆ [P, T]` (`P ≥ 2`) with `p ∤ T` and `p^8 ≤ T`,
     `∑_{p ∈ 𝒫} ∑_{1 ≤ h ≤ ⌊X / p^2⌋, p^2 h ≠ T} τ(p^2 h) τ(|T - p^2 h|) ≤ (24 (T + X) / P) (1 + H_{T + X})^3`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Elementary Divisor Submultiplicativity and Cauchy–Schwarz Helpers -/

/-- Divisor count is submultiplicative on `ℕ`: `τ(a b) ≤ τ(a) τ(b)`. -/
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun d : ℕ => (Nat.gcd d a, d / Nat.gcd d a)) ?_ ?_
  · intro d hd
    have hdab : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    have hg_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d ha
    have hga : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have hgd : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
    have hcop : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_dvd : (Nat.gcd d a) * (d / Nat.gcd d a) ∣
        (Nat.gcd d a) * ((a / Nat.gcd d a) * b) := by
      have h1 : Nat.gcd d a * (d / Nat.gcd d a) = d := Nat.mul_div_cancel' hgd
      have h2 : Nat.gcd d a * ((a / Nat.gcd d a) * b) = a * b := by
        rw [← mul_assoc, Nat.mul_div_cancel' hga]
      rwa [h1, h2]
    have hd'_dvd_mul : (d / Nat.gcd d a) ∣ (a / Nat.gcd d a) * b :=
      Nat.dvd_of_mul_dvd_mul_left hg_pos hmul_dvd
    have hd'_dvd_b : (d / Nat.gcd d a) ∣ b := hcop.dvd_of_dvd_mul_left hd'_dvd_mul
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hga, ha.ne'⟩, Nat.mem_divisors.mpr ⟨hd'_dvd_b, hb.ne'⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 : Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) = d₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)
    have h2 : Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) = d₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
    have hfst : Nat.gcd d₁ a = Nat.gcd d₂ a := congrArg Prod.fst heq
    have hsnd : d₁ / Nat.gcd d₁ a = d₂ / Nat.gcd d₂ a := congrArg Prod.snd heq
    rw [← h1, ← h2, hsnd, hfst]

/-- Finite real Cauchy–Schwarz inequality in square-root form. -/
private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i * g i ≤
      Real.sqrt ((∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2)) := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hnn : 0 ≤ ∑ i ∈ s, f i * g i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hf i hi) (hg i hi)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- Sum inequality along an injection on finite sets with nonnegative codomain terms. -/
private lemma sum_le_sum_of_injOn_nonneg {α β : Type*} {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (i : α → β)
    (hi : ∀ a ∈ s, i a ∈ t) (hinj : Set.InjOn i (s : Set α))
    (hg : ∀ b ∈ t, b ∉ s.image i → 0 ≤ g b)
    (hfg : ∀ a ∈ s, f a ≤ g (i a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b :=
  (Finset.sum_le_sum hfg).trans
    (by
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hi) hg)

/-! ## §2. Obstructions to Per-Modulus Multiplication and Unrestricted Large-Step Affine Bounds -/

/-- **Per-Modulus Prime-Power Multiplication Obstruction:**
for `T ≥ 6` and `Q ≥ T - 4`, the modulus `q = T - 4 ∈ [1, Q]` hits the proper prime power `n = 4`
with weight `Λ(4) = log 2`, forcing `Q` times the single-modulus proper-prime-power sum to be at
least `Q log 2`. -/
theorem per_modulus_prime_power_multiplication_obstruction
    {T Q : ℕ} (hT : 6 ≤ T) (hQ : T - 4 ≤ Q) :
    ∃ q ∈ Finset.Icc 1 Q,
      Real.log 2 ≤
        ∑ n ∈ (Finset.Icc 1 T).filter (fun n => n ≠ T ∧ ¬ n.Prime ∧ q ∣ (T - n)),
          ArithmeticFunction.vonMangoldt n ∧
      (Q : ℝ) * Real.log 2 ≤
        (Q : ℝ) * ∑ n ∈ (Finset.Icc 1 T).filter (fun n => n ≠ T ∧ ¬ n.Prime ∧ q ∣ (T - n)),
          ArithmeticFunction.vonMangoldt n := by
  refine ⟨T - 4, Finset.mem_Icc.mpr ⟨by omega, hQ⟩, ?_⟩
  have hnot4 : ¬ Nat.Prime 4 := by
    intro h4
    rcases h4.eq_one_or_self_of_dvd 2 ⟨2, by ring⟩ with h | h <;> omega
  have h4mem : 4 ∈ (Finset.Icc 1 T).filter (fun n => n ≠ T ∧ ¬ n.Prime ∧ (T - 4) ∣ (T - n)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, hnot4, dvd_rfl⟩
    omega
  have hΛ4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := by ring
    rw [h4eq, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    push_cast
    rfl
  have hle : Real.log 2 ≤
      ∑ n ∈ (Finset.Icc 1 T).filter (fun n => n ≠ T ∧ ¬ n.Prime ∧ (T - 4) ∣ (T - n)),
        ArithmeticFunction.vonMangoldt n := by
    rw [← hΛ4]
    exact Finset.single_le_sum (f := ArithmeticFunction.vonMangoldt)
      (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) h4mem
  exact ⟨hle, mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg Q)⟩

/-- Recursive odd Bertrand prime sequence `p_0 = 3`, `p_j < p_{j+1} ≤ 2 p_j`. -/
private noncomputable def oddBertrandPrime : ℕ → ℕ
  | 0 => 3
  | k + 1 =>
    if h : oddBertrandPrime k ≠ 0 then
      Classical.choose (Nat.exists_prime_lt_and_le_two_mul (oddBertrandPrime k) h)
    else 3

private lemma oddBertrandPrime_spec (j : ℕ) :
    (oddBertrandPrime j).Prime ∧ 3 ≤ oddBertrandPrime j ∧ oddBertrandPrime j ≤ 3 * 2 ^ j := by
  induction j with
  | zero =>
    change Nat.Prime 3 ∧ 3 ≤ 3 ∧ 3 ≤ 3 * 2 ^ 0
    exact ⟨Nat.prime_three, le_rfl, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨hpk, hge3, hle⟩
    have hne : oddBertrandPrime k ≠ 0 := by omega
    have hstep : oddBertrandPrime (k + 1) =
        Classical.choose (Nat.exists_prime_lt_and_le_two_mul (oddBertrandPrime k) hne) := by
      rw [oddBertrandPrime, dif_pos hne]
    obtain ⟨hp_next, hlt, hle2⟩ :=
      Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (oddBertrandPrime k) hne)
    rw [← hstep] at hp_next hlt hle2
    refine ⟨hp_next, by omega, ?_⟩
    rw [pow_succ]
    omega

private lemma oddBertrandPrime_strictMono : StrictMono oddBertrandPrime := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hge3 := (oddBertrandPrime_spec k).2.1
  have hne : oddBertrandPrime k ≠ 0 := by omega
  have hstep : oddBertrandPrime (k + 1) =
      Classical.choose (Nat.exists_prime_lt_and_le_two_mul (oddBertrandPrime k) hne) := by
    rw [oddBertrandPrime, dif_pos hne]
  obtain ⟨_, hlt, _⟩ :=
    Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (oddBertrandPrime k) hne)
  rwa [← hstep] at hlt

/-- **Unrestricted Large-Step Coprime Affine Divisor-Sum Obstruction:**
for every `C > 0` and `A : ℕ`, there exist an even target `T ≥ 4` and an integer `1 ≤ m < T` with
`gcd(m, T) = 1` such that `C · (T / m) · (1 + log T)^A < ∑_{1 ≤ h ≤ T / m} τ(h) τ(T - m h)`. -/
theorem unrestricted_coprime_step_divisor_obstruction (C : ℝ) (A : ℕ) :
    ∃ T m : ℕ,
      Even T ∧ 4 ≤ T ∧ 1 ≤ m ∧ m < T ∧ Nat.Coprime m T ∧
      C * ((T : ℝ) / (m : ℝ)) * (1 + Real.log (T : ℝ)) ^ A <
        ∑ h ∈ Finset.Icc 1 (T / m),
          (h.divisors.card : ℝ) * ((T - m * h).divisors.card : ℝ) := by
  -- Use `(x ^ (2 * A)) / exp (x * (log 2 / 2)) → 0` to choose `k ≥ 1` where `2^k` dominates.
  have hlim : Filter.Tendsto
      (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (2 * A)) * Real.exp (-((k : ℝ) * (Real.log 2 / 2))))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * A)
    have hc : (0 : ℝ) < Real.log 2 / 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hcomp : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (Real.log 2 / 2))
        Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.atTop_mul_const hc ?_
      exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := h1.comp hcomp
    have hscale : Filter.Tendsto
        (fun k : ℕ => (((Real.log 2 / 2) ^ (2 * A))⁻¹ * Real.exp (Real.log 2 / 2)) *
          ((((k + 1 : ℕ) : ℝ) * (Real.log 2 / 2)) ^ (2 * A) *
            Real.exp (-(((k + 1 : ℕ) : ℝ) * (Real.log 2 / 2)))))
        Filter.atTop (nhds ((((Real.log 2 / 2) ^ (2 * A))⁻¹ * Real.exp (Real.log 2 / 2)) * 0)) :=
      h2.const_mul _
    rw [mul_zero] at hscale
    refine hscale.congr fun k => ?_
    rw [mul_pow]
    have hne : (Real.log 2 / 2) ^ (2 * A) ≠ 0 := pow_ne_zero _ hc.ne'
    have hexp : Real.exp (Real.log 2 / 2) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) * (Real.log 2 / 2))) =
        Real.exp (-((k : ℝ) * (Real.log 2 / 2))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((Real.log 2 / 2) ^ (2 * A))⁻¹ * Real.exp (Real.log 2 / 2) *
          (((k + 1 : ℕ) : ℝ) ^ (2 * A) * (Real.log 2 / 2) ^ (2 * A) *
            Real.exp (-(((k + 1 : ℕ) : ℝ) * (Real.log 2 / 2))))
        = (((k + 1 : ℕ) : ℝ) ^ (2 * A) *
            (((Real.log 2 / 2) ^ (2 * A))⁻¹ * (Real.log 2 / 2) ^ (2 * A))) *
          (Real.exp (Real.log 2 / 2) *
            Real.exp (-(((k + 1 : ℕ) : ℝ) * (Real.log 2 / 2)))) := by ring
      _ = ((k + 1 : ℕ) : ℝ) ^ (2 * A) * Real.exp (-((k : ℝ) * (Real.log 2 / 2))) := by
          rw [inv_mul_cancel₀ hne, mul_one, hexp]
  let Mconst : ℝ := max 1 (2 * max 0 C * (3 : ℝ) ^ A)
  have hMconst_pos : 0 < Mconst := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev := (Metric.tendsto_atTop.mp hlim) (1 / (2 * Mconst)) (by positivity)
  rcases hev with ⟨K₀, hK₀⟩
  let k : ℕ := max 1 K₀
  have hk1 : 1 ≤ k := le_max_left 1 K₀
  have hkK : K₀ ≤ k := le_max_right 1 K₀
  have hsmall := hK₀ k hkK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  let B : ℕ := ∏ j ∈ Finset.range k, oddBertrandPrime j
  have hB_ge3 : 3 ≤ B := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    dsimp only [B]
    rw [← Finset.mul_prod_erase (Finset.range k) oddBertrandPrime h0]
    have h0_ge : 3 ≤ oddBertrandPrime 0 := (oddBertrandPrime_spec 0).2.1
    have hrest_pos : 1 ≤ ∏ j ∈ (Finset.range k).erase 0, oddBertrandPrime j :=
      Finset.prod_pos fun j _ => lt_of_lt_of_le (by omega) (oddBertrandPrime_spec j).2.1
    nlinarith
  have hB_odd : ∀ j ∈ Finset.range k, ¬ (2 ∣ oddBertrandPrime j) := by
    intro j _ h2d
    rcases (oddBertrandPrime_spec j) with ⟨hpj, hge3, _⟩
    rcases hpj.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
  have h2_not_dvd_B : ¬ (2 ∣ B) := by
    intro h2B
    obtain ⟨j, hj, h2j⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime h2B
    exact hB_odd j hj h2j
  -- Subset products inject `powerset (range k)` into `B.divisors`.
  have htau_B : 2 ^ k ≤ B.divisors.card := by
    rw [← Finset.card_range k, ← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun J : Finset ℕ => ∏ j ∈ J, oddBertrandPrime j) ?_ ?_
    · intro J hJ
      have hsub : J ⊆ Finset.range k := Finset.mem_powerset.mp hJ
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset J (Finset.range k) oddBertrandPrime hsub, by omega⟩
    · intro J₁ hJ₁ J₂ hJ₂ heq
      dsimp only at heq
      have hsub₁ : J₁ ⊆ Finset.range k := Finset.mem_powerset.mp hJ₁
      have hsub₂ : J₂ ⊆ Finset.range k := Finset.mem_powerset.mp hJ₂
      ext i
      constructor <;> intro hi
      · have hdvd₁ : oddBertrandPrime i ∣ ∏ j ∈ J₁, oddBertrandPrime j :=
          Finset.dvd_prod_of_mem _ hi
        rw [heq] at hdvd₁
        have hpi := (oddBertrandPrime_spec i).1
        obtain ⟨j, hj₂, hdiv⟩ := Prime.exists_mem_finset_dvd hpi.prime hdvd₁
        have hpj := (oddBertrandPrime_spec j).1
        rcases hpj.eq_one_or_self_of_dvd _ hdiv with h1 | heqp
        · have := hpi.two_le; omega
        · rwa [← oddBertrandPrime_strictMono.injective heqp] at hj₂
      · have hdvd₂ : oddBertrandPrime i ∣ ∏ j ∈ J₂, oddBertrandPrime j :=
          Finset.dvd_prod_of_mem _ hi
        rw [← heq] at hdvd₂
        have hpi := (oddBertrandPrime_spec i).1
        obtain ⟨j, hj₁, hdiv⟩ := Prime.exists_mem_finset_dvd hpi.prime hdvd₂
        have hpj := (oddBertrandPrime_spec j).1
        rcases hpj.eq_one_or_self_of_dvd _ hdiv with h1 | heqp
        · have := hpi.two_le; omega
        · rwa [← oddBertrandPrime_strictMono.injective heqp] at hj₁
  let m : ℕ := B + 2
  let T : ℕ := 2 * B + 2
  refine ⟨T, m, ⟨B + 1, by dsimp only [T]; ring⟩, by omega, by omega, by omega, ?_, ?_⟩
  · -- `Nat.Coprime (B + 2) (2 * B + 2)`
    refine Nat.coprime_of_dvd' fun p hp hpm hpT => ?_
    have hp2 : p ∣ 2 := by
      have h2m : p ∣ 2 * (B + 2) := dvd_mul_of_dvd_right hpm 2
      have hsub : 2 * (B + 2) - (2 * B + 2) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub h2m hpT
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hp2 with rfl | rfl
    · exact dvd_rfl
    · exfalso
      have h2B : 2 ∣ B := by
        have hsub : (B + 2) - 2 = B := by omega
        rw [← hsub]
        exact Nat.dvd_sub hpm dvd_rfl
      exact h2_not_dvd_B h2B
  · -- Upper bound `log T` and compare with `2^k`.
    have hdiv_eq : T / m = 1 := by
      dsimp only [T, m]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hrat_le : (T : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : T ≤ 2 * m := by dsimp only [T, m]; omega
      exact_mod_cast hnat
    have hB_le : B ≤ 4 ^ (k * (k + 1)) := by
      have hterm : ∀ j ∈ Finset.range k, oddBertrandPrime j ≤ 4 ^ (k + 1) := by
        intro j hj
        have hj_lt : j < k := Finset.mem_range.mp hj
        have h1 : oddBertrandPrime j ≤ 3 * 2 ^ j := (oddBertrandPrime_spec j).2.2
        have h2 : 3 * 2 ^ j ≤ 4 * 4 ^ j := by
          have : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by omega) j
          omega
        calc
          oddBertrandPrime j ≤ 4 * 4 ^ j := h1.trans h2
          _ = 4 ^ (j + 1) := by rw [pow_succ']
          _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        B = ∏ j ∈ Finset.range k, oddBertrandPrime j := rfl
        _ ≤ ∏ _j ∈ Finset.range k, 4 ^ (k + 1) := Finset.prod_le_prod' hterm
        _ = (4 ^ (k + 1)) ^ k := by rw [Finset.prod_const, Finset.card_range]
        _ = 4 ^ (k * (k + 1)) := by rw [← pow_mul, mul_comm]
    have hT_le_exp : (T : ℝ) ≤ Real.exp (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have hT4B : T ≤ 4 * B := by dsimp only [T]; omega
      have hT_pow : T ≤ 4 ^ ((k + 1) ^ 2) := by
        calc
          T ≤ 4 * 4 ^ (k * (k + 1)) := hT4B.trans (Nat.mul_le_mul_left 4 hB_le)
          _ = 4 ^ (k * (k + 1) + 1) := by rw [pow_succ']
          _ ≤ 4 ^ ((k + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      have h4_le_e2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by ring] at h2
      calc
        (T : ℝ) ≤ ((4 ^ ((k + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hT_pow
        _ = (4 : ℝ) ^ ((k + 1) ^ 2) := by push_cast; rfl
        _ ≤ (Real.exp 2) ^ ((k + 1) ^ 2) := pow_le_pow_left₀ (by positivity) h4_le_e2 _
        _ = Real.exp (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
    have h1log_le : 1 + Real.log (T : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hlog : Real.log (T : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have hl := Real.log_le_log (by positivity) hT_le_exp
        rwa [Real.log_exp] at hl
      have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        nlinarith
      linarith
    have h1log_nn : 0 ≤ 1 + Real.log (T : ℝ) := by
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
      linarith [Real.log_nonneg this]
    have hlhs_le :
        C * ((T : ℝ) / (m : ℝ)) * (1 + Real.log (T : ℝ)) ^ A ≤
          Mconst * ((k + 1 : ℕ) : ℝ) ^ (2 * A) := by
      have hC_le : C ≤ max 0 C := le_max_right 0 C
      have hpow_le : (1 + Real.log (T : ℝ)) ^ A ≤ (3 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ A :=
        pow_le_pow_left₀ h1log_nn h1log_le A
      have hrat_nn : 0 ≤ (T : ℝ) / (m : ℝ) := by positivity
      calc
        C * ((T : ℝ) / (m : ℝ)) * (1 + Real.log (T : ℝ)) ^ A
          ≤ max 0 C * 2 * (3 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ A := by
            have h1 : C * ((T : ℝ) / (m : ℝ)) ≤ max 0 C * 2 :=
              (mul_le_mul_of_nonneg_right hC_le hrat_nn).trans
                (mul_le_mul_of_nonneg_left hrat_le (le_max_left 0 C))
            exact mul_le_mul h1 hpow_le (pow_nonneg h1log_nn A) (by positivity)
        _ = (2 * max 0 C * (3 : ℝ) ^ A) * ((k + 1 : ℕ) : ℝ) ^ (2 * A) := by
            rw [mul_pow, ← pow_mul]
            ring
        _ ≤ Mconst * ((k + 1 : ℕ) : ℝ) ^ (2 * A) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
    have hlt_pow : Mconst * ((k + 1 : ℕ) : ℝ) ^ (2 * A) < (2 : ℝ) ^ k := by
      have hexp_pos : 0 < Real.exp (-((k : ℝ) * (Real.log 2 / 2))) := Real.exp_pos _
      have hmul := mul_lt_mul_of_pos_left hsmall (show 0 < 2 * Mconst by positivity)
      rw [mul_div_cancel₀ 1 (by positivity : (2 * Mconst : ℝ) ≠ 0)] at hmul
      have hexp_inv : (Real.exp (-((k : ℝ) * (Real.log 2 / 2))))⁻¹ =
          Real.exp ((k : ℝ) * (Real.log 2 / 2)) := by
        rw [← Real.exp_neg, neg_neg]
      have hstep : 2 * Mconst * ((k + 1 : ℕ) : ℝ) ^ (2 * A) <
          Real.exp ((k : ℝ) * (Real.log 2 / 2)) := by
        have h2 := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hexp_pos)
        rw [one_mul] at h2
        have hcancel : 2 * Mconst *
            (((k + 1 : ℕ) : ℝ) ^ (2 * A) * Real.exp (-((k : ℝ) * (Real.log 2 / 2)))) *
            (Real.exp (-((k : ℝ) * (Real.log 2 / 2))))⁻¹ =
            2 * Mconst * ((k + 1 : ℕ) : ℝ) ^ (2 * A) := by
          calc
            2 * Mconst *
                (((k + 1 : ℕ) : ℝ) ^ (2 * A) * Real.exp (-((k : ℝ) * (Real.log 2 / 2)))) *
                (Real.exp (-((k : ℝ) * (Real.log 2 / 2))))⁻¹
              = 2 * Mconst * ((k + 1 : ℕ) : ℝ) ^ (2 * A) *
                  (Real.exp (-((k : ℝ) * (Real.log 2 / 2))) *
                    (Real.exp (-((k : ℝ) * (Real.log 2 / 2))))⁻¹) := by ring
            _ = 2 * Mconst * ((k + 1 : ℕ) : ℝ) ^ (2 * A) := by
                rw [mul_inv_cancel₀ hexp_pos.ne', mul_one]
        rw [hcancel, hexp_inv] at h2
        exact h2
      have hexp_le_pow : Real.exp ((k : ℝ) * (Real.log 2 / 2)) ≤ (2 : ℝ) ^ k := by
        have hhalf : (k : ℝ) * (Real.log 2 / 2) ≤ (k : ℝ) * Real.log 2 := by
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          nlinarith
        calc
          Real.exp ((k : ℝ) * (Real.log 2 / 2))
            ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hhalf
          _ = (Real.exp (Real.log 2)) ^ k := by rw [Real.exp_nat_mul]
          _ = (2 : ℝ) ^ k := by rw [Real.exp_log (by norm_num)]
      have hpos_pow : 0 < ((k + 1 : ℕ) : ℝ) ^ (2 * A) := by positivity
      linarith [mul_pos hMconst_pos hpos_pow]
    have hrhs_ge : ((2 : ℝ) ^ k) ≤
        ∑ h ∈ Finset.Icc 1 (T / m),
          (h.divisors.card : ℝ) * ((T - m * h).divisors.card : ℝ) := by
      rw [hdiv_eq, Finset.Icc_self, Finset.sum_singleton]
      have h1div : (1 : ℕ).divisors.card = 1 := by simp
      have hsub_eq : T - m * 1 = B := by dsimp only [T, m]; omega
      rw [h1div, Nat.cast_one, one_mul, hsub_eq]
      exact_mod_cast htau_B
    exact (hlhs_le.trans_lt hlt_pow).trans_le hrhs_ge

/-! ## §3. `Q`-Uniform Root-Swapped Proper Prime-Power Multiplicity Bound -/

/-- **`Q`-Uniform Root-Swapped Proper Prime-Power Multiplicity Bound:**
swapping the modulus sum `1 ≤ q ≤ Q` inside bounds the total root-counted proper-prime-power
von Mangoldt weight uniformly in `Q` by
`2 · divisorBoundConst ε · max(T, X)^ε · √X · log X`. -/
theorem sum_root_properPrimePower_vonMangoldt_le
    {ε : ℝ} (hε : 0 < ε) {T X : ℕ} (_hT : 1 ≤ T) (hX : 1 ≤ X) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n => n ≠ T ∧ ¬ n.Prime ∧ q ∣ Int.natAbs ((T : ℤ) - (n : ℤ))),
          ArithmeticFunction.vonMangoldt n ≤
      2 * RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε *
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  let S : Finset ℕ := (Finset.Icc 1 X).filter (fun n => n ≠ T ∧ ¬ n.Prime)
  have hswap :
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ n ∈ (Finset.Icc 1 X).filter
            (fun n => n ≠ T ∧ ¬ n.Prime ∧ q ∣ Int.natAbs ((T : ℤ) - (n : ℤ))),
          ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S,
        ArithmeticFunction.vonMangoldt n *
          (((Finset.Icc 1 Q).filter
              (fun q => q ∣ Int.natAbs ((T : ℤ) - (n : ℤ)))).card : ℝ) := by
    have hlhs :
        (∑ q ∈ Finset.Icc 1 Q,
          ∑ n ∈ (Finset.Icc 1 X).filter
              (fun n => n ≠ T ∧ ¬ n.Prime ∧ q ∣ Int.natAbs ((T : ℤ) - (n : ℤ))),
            ArithmeticFunction.vonMangoldt n) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ S,
          if q ∣ Int.natAbs ((T : ℤ) - (n : ℤ)) then ArithmeticFunction.vonMangoldt n else 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n
      simp only [S, Finset.mem_filter, and_assoc]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hC_pos : 0 ≤ RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε := by
    have := RHTower.Sieve.divisorBoundConst_pos hε; positivity
  have hdiv_le : ∀ n ∈ S,
      (((Finset.Icc 1 Q).filter
          (fun q => q ∣ Int.natAbs ((T : ℤ) - (n : ℤ)))).card : ℝ) ≤
        RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hneT, _⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
    let d : ℕ := Int.natAbs ((T : ℤ) - (n : ℤ))
    have hd_ne : d ≠ 0 := by
      dsimp only [d]
      omega
    have hd_le : d ≤ max T X := by
      dsimp only [d]
      have h1 := le_max_left T X
      have h2 := le_max_right T X
      omega
    have hsub : (Finset.Icc 1 Q).filter (fun q => q ∣ d) ⊆ d.divisors := by
      intro q hq
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hd_ne⟩
    have hcard : (((Finset.Icc 1 Q).filter (fun q => q ∣ d)).card : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine hcard.trans ((RHTower.Sieve.card_divisors_le_rpow hε hd_ne).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_le) hε.le)
      (RHTower.Sieve.divisorBoundConst_pos hε).le
  have hstep1 :
      (∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
          (((Finset.Icc 1 Q).filter
              (fun q => q ∣ Int.natAbs ((T : ℤ) - (n : ℤ)))).card : ℝ)) ≤
        (RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε) *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
    calc
      (∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
          (((Finset.Icc 1 Q).filter
              (fun q => q ∣ Int.natAbs ((T : ℤ) - (n : ℤ)))).card : ℝ))
        ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
            (RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε) :=
          Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_left (hdiv_le n hn) ArithmeticFunction.vonMangoldt_nonneg
      _ = (RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε) *
            ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε) *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Prime),
              ArithmeticFunction.vonMangoldt n := by
          refine mul_le_mul_of_nonneg_left ?_ hC_pos
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨h1, _, h3⟩
          exact Finset.mem_filter.mpr ⟨h1, h3⟩
  have hcheb :
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n ≤
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have hset : (Finset.Icc 1 X).filter (fun n => ¬ n.Prime) =
        (Finset.Ioc 0 ⌊(X : ℝ)⌋₊).filter (fun n => ¬ n.Prime) := by
      rw [Nat.floor_natCast]
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
    rw [hset, ← Chebyshev.psi_sub_theta_eq_sum_not_prime (X : ℝ)]
    exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)
  calc
    (∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
        (((Finset.Icc 1 Q).filter
            (fun q => q ∣ Int.natAbs ((T : ℤ) - (n : ℤ)))).card : ℝ))
      ≤ (RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε) *
          (2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hcheb hC_pos)
    _ = 2 * RHTower.Sieve.divisorBoundConst ε * ((max T X : ℕ) : ℝ) ^ ε *
          Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

/-! ## §4. Shifted Divisor Convolution and Target-Unit Deletion Ledger Bounds -/

/-- **Shifted Divisor Convolution Bound for Mellin Tails:**
for all `T, X : ℕ`, `∑_{1 ≤ r ≤ X, r ≠ T} τ(r) τ(|T - r|) ≤ √(X (T + X)) · H_{max(T, X)}^3`. -/
theorem sum_shifted_divisor_mul_le (T X : ℕ) :
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≠ T),
        (r.divisors.card : ℝ) *
          ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ≤
      Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) *
        (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ) := by
  let S : Finset ℕ := (Finset.Icc 1 X).filter (fun r => r ≠ T)
  let M : ℕ := max T X
  have hcs := sum_mul_le_sqrt_mul_sqrt S
    (fun r => (r.divisors.card : ℝ))
    (fun r => ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
  have h1 : ∑ r ∈ S, (r.divisors.card : ℝ) ^ 2 ≤
      (X : ℝ) * (RHTower.Sieve.invSum M) ^ (3 : ℕ) := by
    have hsub : S ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
    have hle1 : ∑ r ∈ S, (r.divisors.card : ℝ) ^ 2 ≤
        ∑ r ∈ Finset.Icc 1 X, (r.divisors.card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    refine hle1.trans ((RHTower.Sieve.sum_card_divisors_sq_le X).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (RHTower.Sieve.invSum_nonneg X)
        (RHTower.Sieve.invSum_mono (le_max_right T X)) 3)
      (Nat.cast_nonneg X)
  have h2 : ∑ r ∈ S, ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ^ 2 ≤
      ((T + X : ℕ) : ℝ) * (RHTower.Sieve.invSum M) ^ (3 : ℕ) := by
    let S_lt : Finset ℕ := S.filter (fun r => r < T)
    let S_gt : Finset ℕ := S.filter (fun r => ¬ r < T)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun r => r < T)]
    have hlt_le : ∑ r ∈ S_lt, ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 T, (m.divisors.card : ℝ) ^ 2 := by
      have heq : ∑ r ∈ S_lt, ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ^ 2 =
          ∑ r ∈ S_lt, ((T - r).divisors.card : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : r < T := (Finset.mem_filter.mp hr).2
        have hnat : Int.natAbs ((T : ℤ) - (r : ℤ)) = T - r := by omega
        rw [hnat]
      rw [heq]
      refine sum_le_sum_of_injOn_nonneg (fun r : ℕ => T - r) ?_ ?_ (fun _ _ _ => sq_nonneg _)
        (fun _ _ => le_rfl)
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hlt⟩
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ heq'
        dsimp only at heq'
        have hlt₁ : r₁ < T := (Finset.mem_filter.mp hr₁).2
        have hlt₂ : r₂ < T := (Finset.mem_filter.mp hr₂).2
        omega
    have hgt_le : ∑ r ∈ S_gt, ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 X, (m.divisors.card : ℝ) ^ 2 := by
      have heq : ∑ r ∈ S_gt, ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ^ 2 =
          ∑ r ∈ S_gt, ((r - T).divisors.card : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rcases Finset.mem_filter.mp hr with ⟨hrS, hnlt⟩
        have hne : r ≠ T := (Finset.mem_filter.mp hrS).2
        have hnat : Int.natAbs ((T : ℤ) - (r : ℤ)) = r - T := by omega
        rw [hnat]
      rw [heq]
      refine sum_le_sum_of_injOn_nonneg (fun r : ℕ => r - T) ?_ ?_ (fun _ _ _ => sq_nonneg _)
        (fun _ _ => le_rfl)
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hnlt⟩
        rcases Finset.mem_filter.mp hrS with ⟨hrIcc, hne⟩
        rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrX⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ heq'
        dsimp only at heq'
        rcases Finset.mem_filter.mp hr₁ with ⟨hrS₁, hnlt₁⟩
        rcases Finset.mem_filter.mp hr₂ with ⟨hrS₂, hnlt₂⟩
        have hne₁ : r₁ ≠ T := (Finset.mem_filter.mp hrS₁).2
        have hne₂ : r₂ ≠ T := (Finset.mem_filter.mp hrS₂).2
        omega
    have hT_mom : ∑ m ∈ Finset.Icc 1 T, (m.divisors.card : ℝ) ^ 2 ≤
        (T : ℝ) * (RHTower.Sieve.invSum M) ^ (3 : ℕ) :=
      (RHTower.Sieve.sum_card_divisors_sq_le T).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (RHTower.Sieve.invSum_nonneg T)
            (RHTower.Sieve.invSum_mono (le_max_left T X)) 3)
          (Nat.cast_nonneg T))
    have hX_mom : ∑ m ∈ Finset.Icc 1 X, (m.divisors.card : ℝ) ^ 2 ≤
        (X : ℝ) * (RHTower.Sieve.invSum M) ^ (3 : ℕ) :=
      (RHTower.Sieve.sum_card_divisors_sq_le X).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (RHTower.Sieve.invSum_nonneg X)
            (RHTower.Sieve.invSum_mono (le_max_right T X)) 3)
          (Nat.cast_nonneg X))
    push_cast
    linarith
  refine hcs.trans ?_
  have hprod : (∑ r ∈ S, (r.divisors.card : ℝ) ^ 2) *
      (∑ r ∈ S, ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ^ 2) ≤
      ((X : ℝ) * ((T + X : ℕ) : ℝ)) * ((RHTower.Sieve.invSum M) ^ (3 : ℕ)) ^ 2 := by
    have hmul := mul_le_mul h1 h2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg (RHTower.Sieve.invSum_nonneg M) 3))
    refine hmul.trans (le_of_eq (by ring))
  calc
    Real.sqrt ((∑ r ∈ S, (r.divisors.card : ℝ) ^ 2) *
        (∑ r ∈ S, ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ^ 2))
      ≤ Real.sqrt (((X : ℝ) * ((T + X : ℕ) : ℝ)) *
          ((RHTower.Sieve.invSum M) ^ (3 : ℕ)) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) *
          (RHTower.Sieve.invSum M) ^ (3 : ℕ) := by
        rw [Real.sqrt_mul (by positivity),
          Real.sqrt_sq (pow_nonneg (RHTower.Sieve.invSum_nonneg M) 3)]

/-- **Single-Divisor Target-Unit Deletion Bound:**
for every `d ≥ 1` dividing `T`, restricting `1 ≤ r ≤ X, r ≠ T` to multiples `d ∣ r` saves a
factor `(τ(d))^2 / d`. -/
theorem sum_divisor_targetUnitDeletion_le
    {T X d : ℕ} (hd_pos : 1 ≤ d) (hdT : d ∣ T) :
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≠ T ∧ d ∣ r),
        (r.divisors.card : ℝ) *
          ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ≤
      ((d.divisors.card : ℝ) ^ 2 / (d : ℝ)) *
        Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) *
        (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ) := by
  let T' : ℕ := T / d
  have hT_eq : d * T' = T := Nat.mul_div_cancel' hdT
  let X' : ℕ := X / d
  -- Bijection `v ↦ d * v` from `(Icc 1 X').filter (· ≠ T')` onto `(Icc 1 X).filter (r ≠ T ∧ d ∣ r)`.
  have hbij :
      (∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≠ T ∧ d ∣ r),
        (r.divisors.card : ℝ) *
          ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ)) =
      ∑ v ∈ (Finset.Icc 1 X').filter (fun v => v ≠ T'),
        ((d * v).divisors.card : ℝ) *
          ((d * Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ) := by
    refine (Finset.sum_bij' (fun v _ => d * v) (fun r _ => r / d) ?_ ?_ ?_ ?_ ?_).symm
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvIcc, hvne⟩
      rcases Finset.mem_Icc.mp hvIcc with ⟨hv1, hvX'⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ⟨v, rfl⟩⟩
      · exact Nat.mul_pos hd_pos hv1
      · have := Nat.mul_le_mul_left d hvX'
        exact this.trans (Nat.mul_div_le X d)
      · intro heq
        rw [← hT_eq] at heq
        exact hvne (Nat.eq_of_mul_eq_mul_left hd_pos heq)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrIcc, hrne, hdr⟩
      rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrX⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd hr1 hdr) hd_pos
      · exact Nat.div_le_div_right hrX
      · intro heq
        apply hrne
        calc
          r = d * (r / d) := (Nat.mul_div_cancel' hdr).symm
          _ = d * T' := by rw [heq]
          _ = T := hT_eq
    · intro v _
      exact Nat.mul_div_cancel_left v hd_pos
    · intro r hr
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2.2
    · intro v _
      congr 2
      have hfactor : (T : ℤ) - ((d * v : ℕ) : ℤ) = (d : ℤ) * ((T' : ℤ) - (v : ℤ)) := by
        rw [← hT_eq]
        push_cast
        ring
      rw [hfactor, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hbij]
  have hterm :
      (∑ v ∈ (Finset.Icc 1 X').filter (fun v => v ≠ T'),
        ((d * v).divisors.card : ℝ) *
          ((d * Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ)) ≤
      ((d.divisors.card : ℝ) ^ 2) *
        ∑ v ∈ (Finset.Icc 1 X').filter (fun v => v ≠ T'),
          (v.divisors.card : ℝ) *
            ((Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : ((d * v).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (v.divisors.card : ℝ) := by
      exact_mod_cast card_divisors_mul_le d v
    have h2 : ((d * Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ) ≤
        (d.divisors.card : ℝ) * ((Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ) := by
      exact_mod_cast card_divisors_mul_le d (Int.natAbs ((T' : ℤ) - (v : ℤ)))
    calc
      ((d * v).divisors.card : ℝ) *
          ((d * Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ)
        ≤ ((d.divisors.card : ℝ) * (v.divisors.card : ℝ)) *
            ((d.divisors.card : ℝ) *
              ((Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (d.divisors.card : ℝ) ^ 2 *
            ((v.divisors.card : ℝ) *
              ((Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ)) := by ring
  refine hterm.trans ?_
  have hbase := sum_shifted_divisor_mul_le T' X'
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hX'_le : (X' : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR_pos]
    exact_mod_cast (Nat.div_mul_le_self X d)
  have hTX'_le : ((T' + X' : ℕ) : ℝ) ≤ ((T + X : ℕ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR_pos]
    have hnat : (T' + X') * d ≤ T + X := by
      rw [add_mul]
      exact add_le_add (Nat.div_mul_le_self T d) (Nat.div_mul_le_self X d)
    exact_mod_cast hnat
  have hsqrt_le :
      Real.sqrt ((X' : ℝ) * ((T' + X' : ℕ) : ℝ)) ≤
        Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) / (d : ℝ) := by
    have hprod : (X' : ℝ) * ((T' + X' : ℕ) : ℝ) ≤
        ((X : ℝ) * ((T + X : ℕ) : ℝ)) / (d : ℝ) ^ 2 := by
      calc
        (X' : ℝ) * ((T' + X' : ℕ) : ℝ)
          ≤ ((X : ℝ) / (d : ℝ)) * (((T + X : ℕ) : ℝ) / (d : ℝ)) :=
            mul_le_mul hX'_le hTX'_le (Nat.cast_nonneg _) (by positivity)
        _ = ((X : ℝ) * ((T + X : ℕ) : ℝ)) / (d : ℝ) ^ 2 := by
            rw [div_mul_div_comm, sq]
    calc
      Real.sqrt ((X' : ℝ) * ((T' + X' : ℕ) : ℝ))
        ≤ Real.sqrt (((X : ℝ) * ((T + X : ℕ) : ℝ)) / (d : ℝ) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) / (d : ℝ) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hdR_pos.le]
  have hM_le : max T' X' ≤ max T X :=
    max_le_max (Nat.div_le_self T d) (Nat.div_le_self X d)
  have hinv_le : (RHTower.Sieve.invSum (max T' X')) ^ (3 : ℕ) ≤
      (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (RHTower.Sieve.invSum_nonneg _) (RHTower.Sieve.invSum_mono hM_le) 3
  calc
    (d.divisors.card : ℝ) ^ 2 *
        ∑ v ∈ (Finset.Icc 1 X').filter (fun v => v ≠ T'),
          (v.divisors.card : ℝ) *
            ((Int.natAbs ((T' : ℤ) - (v : ℤ))).divisors.card : ℝ)
      ≤ (d.divisors.card : ℝ) ^ 2 *
          ((Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) / (d : ℝ)) *
            (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ)) := by
        refine mul_le_mul_of_nonneg_left (hbase.trans ?_) (sq_nonneg _)
        exact mul_le_mul hsqrt_le hinv_le
          (pow_nonneg (RHTower.Sieve.invSum_nonneg _) 3) (by positivity)
    _ = ((d.divisors.card : ℝ) ^ 2 / (d : ℝ)) *
          Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) *
          (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ) := by ring

/-- **Aggregate Target-Unit Deletion Error Bound:**
summing over all prime factors `p ∣ T` exceeding `Z ≥ 1` bounds the deleted common-prime
root-multiplicity sum by `(8 log T / Z) √(X (T + X)) · H_{max(T, X)}^3`. -/
theorem sum_largePrimeFactors_targetUnitDeletion_le
    {T X Z : ℕ} (hT : 1 ≤ T) (hZ : 1 ≤ Z) :
    ∑ p ∈ T.primeFactors.filter (fun p => Z < p),
        ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≠ T ∧ p ∣ r),
          (r.divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ) ≤
      (8 * Real.log (T : ℝ) / (Z : ℝ)) *
        Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) *
        (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ) := by
  let B : ℝ :=
    Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) * (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (RHTower.Sieve.invSum_nonneg _) 3)
  have hper_prime : ∀ p ∈ T.primeFactors.filter (fun p => Z < p),
      (∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≠ T ∧ p ∣ r),
        (r.divisors.card : ℝ) *
          ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ)) ≤ (4 / (Z : ℝ)) * B := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpF, hZp⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpF
    have hpT : p ∣ T := Nat.dvd_of_mem_primeFactors hpF
    have hstep := sum_divisor_targetUnitDeletion_le (X := X) hprime.pos hpT
    have hcard_p : p.divisors.card = 2 := by
      rw [← pow_one p, Nat.divisors_prime_pow hprime 1, Finset.card_map, Finset.card_range]
    have h4Z : ((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) ≤ 4 / (Z : ℝ) := by
      rw [hcard_p]
      push_cast
      norm_num
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hZ)
        (by exact_mod_cast hZp.le)
    calc
      (∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≠ T ∧ p ∣ r),
          (r.divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ))
        ≤ ((p.divisors.card : ℝ) ^ 2 / (p : ℝ)) * B := by
          simpa only [B, mul_assoc] using hstep
      _ ≤ (4 / (Z : ℝ)) * B := mul_le_mul_of_nonneg_right h4Z hB_nn
  -- `2^(T.primeFactors.card) ≤ T`, so `T.primeFactors.card ≤ 2 * log T` (since `1 / log 2 ≤ 2`).
  have hcard_pf : (T.primeFactors.card : ℝ) ≤ 2 * Real.log (T : ℝ) := by
    have hpow_le_T : 2 ^ T.primeFactors.card ≤ T := by
      have hdvd_T : (∏ p ∈ T.primeFactors, p) ∣ T :=
        (Nat.prod_primeFactors_dvd_iff (by omega : T ≠ 0)).mpr Finset.Subset.rfl
      calc
        2 ^ T.primeFactors.card
          = ∏ _p ∈ T.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ T.primeFactors, p :=
            Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ T := Nat.le_of_dvd hT hdvd_T
    have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he_lt4 : Real.exp 1 ≤ 4 := by
          have := Real.exp_one_lt_d9
          linarith
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at hl
    have hlog_pow : (T.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (T : ℝ) := by
      have hl := Real.log_le_log (by positivity)
        (by exact_mod_cast hpow_le_T : ((2 ^ T.primeFactors.card : ℕ) : ℝ) ≤ (T : ℝ))
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_two] at hl
    have hhalf_mul : (1 / 2 : ℝ) * (T.primeFactors.card : ℝ) ≤
        (T.primeFactors.card : ℝ) * Real.log 2 := by
      have hnn : (0 : ℝ) ≤ (T.primeFactors.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  calc
    ∑ p ∈ T.primeFactors.filter (fun p => Z < p),
        ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r ≠ T ∧ p ∣ r),
          (r.divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - (r : ℤ))).divisors.card : ℝ)
      ≤ ∑ _p ∈ T.primeFactors.filter (fun p => Z < p), (4 / (Z : ℝ)) * B :=
        Finset.sum_le_sum hper_prime
    _ = (((T.primeFactors.filter (fun p => Z < p)).card : ℝ)) * ((4 / (Z : ℝ)) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log (T : ℝ)) * ((4 / (Z : ℝ)) * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hB_nn)
        exact (by exact_mod_cast Finset.card_filter_le _ _ :
          (((T.primeFactors.filter (fun p => Z < p)).card : ℝ)) ≤
            (T.primeFactors.card : ℝ)).trans hcard_pf
    _ = (8 * Real.log (T : ℝ) / (Z : ℝ)) *
          Real.sqrt ((X : ℝ) * ((T + X : ℕ) : ℝ)) *
          (RHTower.Sieve.invSum (max T X)) ^ (3 : ℕ) := by
        dsimp only [B]
        ring

/-! ## §5. Step-Sensitive Coprime Affine Second Divisor Moment & Repeated-Mark Square Tail -/

/-- Exact 3-factor ordered factorization finset of `u`. -/
private def threeFactorTuples (u : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (u.divisors ×ˢ (u.divisors ×ˢ u.divisors)).filter (fun t => t.1 * t.2.1 * t.2.2 = u)

/-- Exact 4-factor ordered factorization finset of `n`. -/
private def fourFactorTuples (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (n.divisors ×ˢ (n.divisors ×ˢ (n.divisors ×ˢ n.divisors))).filter
    (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n)

/-- Elementary injection `(a, b) ↦ (gcd(a, b), a / gcd(a, b), b / gcd(a, b), n / lcm(a, b))`
proving `τ(n)^2 ≤ τ_4(n)` for all `n ≥ 1`. -/
private lemma card_divisors_sq_le_fourFactorTuples {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card ^ 2 ≤ (fourFactorTuples n).card := by
  rw [sq, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ =>
      (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2, n / Nat.lcm p.1 p.2))
    ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha_mem, hb_mem⟩
    have ha_dvd : p.1 ∣ n := (Nat.mem_divisors.mp ha_mem).1
    have hb_dvd : p.2 ∣ n := (Nat.mem_divisors.mp hb_mem).1
    have ha_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos ha_dvd hn
    let g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 ha_pos
    have hga : g ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
    have hgb : g ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
    have hlcm_eq : g * (p.1 / g) * (p.2 / g) = Nat.lcm p.1 p.2 := by
      rw [Nat.mul_div_cancel' hga]
      have hgl : g * Nat.lcm p.1 p.2 = g * (p.1 * (p.2 / g)) := by
        calc
          g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
          _ = p.1 * (g * (p.2 / g)) := by rw [Nat.mul_div_cancel' hgb]
          _ = g * (p.1 * (p.2 / g)) := by ring
      exact (Nat.eq_of_mul_eq_mul_left hg_pos hgl).symm
    have hlcm_dvd : Nat.lcm p.1 p.2 ∣ n := Nat.lcm_dvd ha_dvd hb_dvd
    have hprod : g * (p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2) = n := by
      rw [hlcm_eq]
      exact Nat.mul_div_cancel' hlcm_dvd
    have hmem_div : ∀ x : ℕ, x ∣ n → x ∈ n.divisors := fun x hx =>
      Nat.mem_divisors.mpr ⟨hx, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
      ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩, hprod⟩
    · refine hmem_div _ ⟨(p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2), ?_⟩
      change n = g * ((p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2))
      calc
        n = g * (p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2) := hprod.symm
        _ = g * ((p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2)) := by ring
    · refine hmem_div _ ⟨g * (p.2 / g) * (n / Nat.lcm p.1 p.2), ?_⟩
      change n = (p.1 / g) * (g * (p.2 / g) * (n / Nat.lcm p.1 p.2))
      calc
        n = g * (p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2) := hprod.symm
        _ = (p.1 / g) * (g * (p.2 / g) * (n / Nat.lcm p.1 p.2)) := by ring
    · refine hmem_div _ ⟨g * (p.1 / g) * (n / Nat.lcm p.1 p.2), ?_⟩
      change n = (p.2 / g) * (g * (p.1 / g) * (n / Nat.lcm p.1 p.2))
      calc
        n = g * (p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2) := hprod.symm
        _ = (p.2 / g) * (g * (p.1 / g) * (n / Nat.lcm p.1 p.2)) := by ring
    · refine hmem_div _ ⟨g * (p.1 / g) * (p.2 / g), ?_⟩
      change n = (n / Nat.lcm p.1 p.2) * (g * (p.1 / g) * (p.2 / g))
      calc
        n = g * (p.1 / g) * (p.2 / g) * (n / Nat.lcm p.1 p.2) := hprod.symm
        _ = (n / Nat.lcm p.1 p.2) * (g * (p.1 / g) * (p.2 / g)) := by ring
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg Prod.fst heq
    have h2 : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 :=
      congrArg (fun t => t.2.1) heq
    have h3 : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 :=
      congrArg (fun t => t.2.2.1) heq
    ext
    · calc
        p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := by rw [h2, h1]
        _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    · calc
        p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := by rw [h3, h1]
        _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- Deleting a largest factor from each 4-tuple bounds `τ(n)^2` (`1 ≤ n ≤ Nmax`) by four times
the `threeFactorTuples` count over divisors `u ∣ n` with `u^4 ≤ Nmax^3`. -/
private lemma card_divisors_sq_le_four_mul_sum_threeFactorTuples
    {n Nmax : ℕ} (hn : 1 ≤ n) (hnN : n ≤ Nmax) :
    n.divisors.card ^ 2 ≤
      4 * ∑ u ∈ n.divisors.filter (fun u => u ^ 4 ≤ Nmax ^ 3), (threeFactorTuples u).card := by
  let F1 := (fourFactorTuples n).filter (fun t => n ≤ t.1 ^ 4)
  let F2 := (fourFactorTuples n).filter (fun t => n ≤ t.2.1 ^ 4)
  let F3 := (fourFactorTuples n).filter (fun t => n ≤ t.2.2.1 ^ 4)
  let F4 := (fourFactorTuples n).filter (fun t => n ≤ t.2.2.2 ^ 4)
  have hcover : fourFactorTuples n ⊆ F1 ∪ F2 ∪ F3 ∪ F4 := by
    intro t ht
    have hprod : t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = n := (Finset.mem_filter.mp ht).2
    let dm := max (max t.1 t.2.1) (max t.2.2.1 t.2.2.2)
    have h1 : t.1 ≤ dm := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : t.2.1 ≤ dm := (le_max_right _ _).trans (le_max_left _ _)
    have h3 : t.2.2.1 ≤ dm := (le_max_left _ _).trans (le_max_right _ _)
    have h4 : t.2.2.2 ≤ dm := (le_max_right _ _).trans (le_max_right _ _)
    have hn_le_dm4 : n ≤ dm ^ 4 := by
      rw [← hprod]
      calc
        t.1 * t.2.1 * t.2.2.1 * t.2.2.2
          ≤ dm * dm * dm * dm :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        _ = dm ^ 4 := by ring
    simp only [Finset.mem_union, F1, F2, F3, F4, Finset.mem_filter, ht, true_and]
    rcases max_choice (max t.1 t.2.1) (max t.2.2.1 t.2.2.2) with hL | hR
    · rcases max_choice t.1 t.2.1 with h1' | h2'
      · left; left; left; simpa only [dm, hL, h1'] using hn_le_dm4
      · left; left; right; simpa only [dm, hL, h2'] using hn_le_dm4
    · rcases max_choice t.2.2.1 t.2.2.2 with h3' | h4'
      · left; right; simpa only [dm, hR, h3'] using hn_le_dm4
      · right; simpa only [dm, hR, h4'] using hn_le_dm4
  -- Coordinate swaps give `F1.card = F4.card`, `F2.card = F4.card`, `F3.card = F4.card`.
  have hF1 : F1.card = F4.card := by
    refine Finset.card_bij'
      (fun t _ => (t.2.2.2, t.2.1, t.2.2.1, t.1))
      (fun t _ => (t.2.2.2, t.2.1, t.2.2.1, t.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht4, hpow⟩
      rcases Finset.mem_filter.mp ht4 with ⟨hmem, hprod⟩
      rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
      rcases Finset.mem_product.mp hm2 with ⟨hd2, hm3⟩
      rcases Finset.mem_product.mp hm3 with ⟨hd3, hd4⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hd4, Finset.mem_product.mpr ⟨hd2, Finset.mem_product.mpr ⟨hd3, hd1⟩⟩⟩, ?_⟩, hpow⟩
      dsimp only
      linarith [show t.2.2.2 * t.2.1 * t.2.2.1 * t.1 = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 by ring]
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht4, hpow⟩
      rcases Finset.mem_filter.mp ht4 with ⟨hmem, hprod⟩
      rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
      rcases Finset.mem_product.mp hm2 with ⟨hd2, hm3⟩
      rcases Finset.mem_product.mp hm3 with ⟨hd3, hd4⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hd4, Finset.mem_product.mpr ⟨hd2, Finset.mem_product.mpr ⟨hd3, hd1⟩⟩⟩, ?_⟩, hpow⟩
      dsimp only
      linarith [show t.2.2.2 * t.2.1 * t.2.2.1 * t.1 = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 by ring]
  have hF2 : F2.card = F4.card := by
    refine Finset.card_bij'
      (fun t _ => (t.1, t.2.2.2, t.2.2.1, t.2.1))
      (fun t _ => (t.1, t.2.2.2, t.2.2.1, t.2.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht4, hpow⟩
      rcases Finset.mem_filter.mp ht4 with ⟨hmem, hprod⟩
      rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
      rcases Finset.mem_product.mp hm2 with ⟨hd2, hm3⟩
      rcases Finset.mem_product.mp hm3 with ⟨hd3, hd4⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hd1, Finset.mem_product.mpr ⟨hd4, Finset.mem_product.mpr ⟨hd3, hd2⟩⟩⟩, ?_⟩, hpow⟩
      dsimp only
      linarith [show t.1 * t.2.2.2 * t.2.2.1 * t.2.1 = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 by ring]
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht4, hpow⟩
      rcases Finset.mem_filter.mp ht4 with ⟨hmem, hprod⟩
      rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
      rcases Finset.mem_product.mp hm2 with ⟨hd2, hm3⟩
      rcases Finset.mem_product.mp hm3 with ⟨hd3, hd4⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hd1, Finset.mem_product.mpr ⟨hd4, Finset.mem_product.mpr ⟨hd3, hd2⟩⟩⟩, ?_⟩, hpow⟩
      dsimp only
      linarith [show t.1 * t.2.2.2 * t.2.2.1 * t.2.1 = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 by ring]
  have hF3 : F3.card = F4.card := by
    refine Finset.card_bij'
      (fun t _ => (t.1, t.2.1, t.2.2.2, t.2.2.1))
      (fun t _ => (t.1, t.2.1, t.2.2.2, t.2.2.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht4, hpow⟩
      rcases Finset.mem_filter.mp ht4 with ⟨hmem, hprod⟩
      rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
      rcases Finset.mem_product.mp hm2 with ⟨hd2, hm3⟩
      rcases Finset.mem_product.mp hm3 with ⟨hd3, hd4⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hd1, Finset.mem_product.mpr ⟨hd2, Finset.mem_product.mpr ⟨hd4, hd3⟩⟩⟩, ?_⟩, hpow⟩
      dsimp only
      linarith [show t.1 * t.2.1 * t.2.2.2 * t.2.2.1 = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 by ring]
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht4, hpow⟩
      rcases Finset.mem_filter.mp ht4 with ⟨hmem, hprod⟩
      rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
      rcases Finset.mem_product.mp hm2 with ⟨hd2, hm3⟩
      rcases Finset.mem_product.mp hm3 with ⟨hd3, hd4⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hd1, Finset.mem_product.mpr ⟨hd2, Finset.mem_product.mpr ⟨hd4, hd3⟩⟩⟩, ?_⟩, hpow⟩
      dsimp only
      linarith [show t.1 * t.2.1 * t.2.2.2 * t.2.2.1 = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 by ring]
  -- Inject `F4` into `Sigma threeFactorTuples` over `n.divisors.filter (u^4 ≤ Nmax^3)`.
  let Uset := n.divisors.filter (fun u => u ^ 4 ≤ Nmax ^ 3)
  have hF4_le : F4.card ≤ ∑ u ∈ Uset, (threeFactorTuples u).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun t : ℕ × ℕ × ℕ × ℕ => ⟨t.1 * t.2.1 * t.2.2.1, (t.1, t.2.1, t.2.2.1)⟩) ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht4, hpow⟩
      have hprod : (t.1 * t.2.1 * t.2.2.1) * t.2.2.2 = n := (Finset.mem_filter.mp ht4).2
      let u := t.1 * t.2.1 * t.2.2.1
      have hu_dvd : u ∣ n := ⟨t.2.2.2, hprod.symm⟩
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd hn
      have hu4_le : u ^ 4 ≤ Nmax ^ 3 := by
        have hmul : u ^ 4 * n ≤ n ^ 3 * n := by
          calc
            u ^ 4 * n ≤ u ^ 4 * t.2.2.2 ^ 4 := Nat.mul_le_mul_left (u ^ 4) hpow
            _ = (u * t.2.2.2) ^ 4 := by ring
            _ = n ^ 4 := by rw [hprod]
            _ = n ^ 3 * n := by ring
        exact (Nat.le_of_mul_le_mul_right hmul hn).trans (Nat.pow_le_pow_left hnN 3)
      have hu_mem : u ∈ Uset :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd, by omega⟩, hu4_le⟩
      have hdiv_u : ∀ x : ℕ, x ∣ u → x ∈ u.divisors := fun x hx =>
        Nat.mem_divisors.mpr ⟨hx, hu_pos.ne'⟩
      refine Finset.mem_sigma.mpr ⟨hu_mem, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, rfl⟩⟩
      · exact hdiv_u t.1 ⟨t.2.1 * t.2.2.1, by dsimp only [u]; ring⟩
      · exact hdiv_u t.2.1 ⟨t.1 * t.2.2.1, by dsimp only [u]; ring⟩
      · exact hdiv_u t.2.2.1 ⟨t.1 * t.2.1, by dsimp only [u]; ring⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
      rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
      have hsnd : (a₁, b₁, c₁) = (a₂, b₂, c₂) := congrArg Sigma.snd heq
      simp only [Prod.mk.injEq] at hsnd
      rcases hsnd with ⟨rfl, rfl, rfl⟩
      have hp₁ : (a₁ * b₁ * c₁) * d₁ = n :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
      have hp₂ : (a₁ * b₁ * c₁) * d₂ = n :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
      have hu_pos : 0 < a₁ * b₁ * c₁ :=
        Nat.pos_of_dvd_of_pos ⟨d₁, hp₁.symm⟩ hn
      have h4 : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left hu_pos (hp₁.trans hp₂.symm)
      rw [h4]
  calc
    n.divisors.card ^ 2 ≤ (fourFactorTuples n).card := card_divisors_sq_le_fourFactorTuples hn
    _ ≤ (F1 ∪ F2 ∪ F3 ∪ F4).card := Finset.card_le_card hcover
    _ ≤ ((F1 ∪ F2 ∪ F3).card) + F4.card := Finset.card_union_le _ _
    _ ≤ ((F1 ∪ F2).card + F3.card) + F4.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((F1.card + F2.card) + F3.card) + F4.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ = 4 * F4.card := by rw [hF1, hF2, hF3]; omega
    _ ≤ 4 * ∑ u ∈ Uset, (threeFactorTuples u).card := Nat.mul_le_mul_left 4 hF4_le

/-- Harmonic moments of `threeFactorTuples` on `Icc 1 U`:
`∑_{1 ≤ u ≤ U} τ_3(u) / u ≤ H_U^3` and `∑_{1 ≤ u ≤ U} τ_3(u) ≤ U · H_U^2`. -/
private lemma sum_threeFactorTuples_bounds (U : ℕ) :
    (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ) / (u : ℝ) ≤
      (RHTower.Sieve.invSum U) ^ (3 : ℕ)) ∧
    (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ) ≤
      (U : ℝ) * (RHTower.Sieve.invSum U) ^ (2 : ℕ)) := by
  let B3 : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 U) ×ˢ ((Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U))
  refine ⟨?_, ?_⟩
  · -- Weighted reciprocal sum `≤ H_U^3` via injection of `Sigma threeFactorTuples` into `B3`.
    have hlhs :
        (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ) / (u : ℝ)) =
        ∑ x ∈ (Finset.Icc 1 U).sigma threeFactorTuples,
          (1 / (x.2.1 : ℝ)) * ((1 / (x.2.2.1 : ℝ)) * (1 / (x.2.2.2 : ℝ))) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hterm : ∀ t ∈ threeFactorTuples u,
          (1 / (t.1 : ℝ)) * ((1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) = 1 / (u : ℝ) := by
        intro t ht
        have hp : t.1 * t.2.1 * t.2.2 = u := (Finset.mem_filter.mp ht).2
        rw [← hp]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hlhs]
    have hle_B3 :
        (∑ x ∈ (Finset.Icc 1 U).sigma threeFactorTuples,
          (1 / (x.2.1 : ℝ)) * ((1 / (x.2.2.1 : ℝ)) * (1 / (x.2.2.2 : ℝ)))) ≤
        ∑ t ∈ B3, (1 / (t.1 : ℝ)) * ((1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) := by
      refine sum_le_sum_of_injOn_nonneg
        (fun x : (u : ℕ) × (ℕ × ℕ × ℕ) => x.2) ?_ ?_ (fun _ _ _ => by positivity)
        (fun _ _ => le_rfl)
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨huIcc, ht3⟩
        rcases Finset.mem_Icc.mp huIcc with ⟨hu1, huU⟩
        rcases Finset.mem_filter.mp ht3 with ⟨hmem, hprod⟩
        rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
        rcases Finset.mem_product.mp hm2 with ⟨hd2, hd3⟩
        have h1 : x.2.1 ∣ x.1 := (Nat.mem_divisors.mp hd1).1
        have h2 : x.2.2.1 ∣ x.1 := (Nat.mem_divisors.mp hd2).1
        have h3 : x.2.2.2 ∣ x.1 := (Nat.mem_divisors.mp hd3).1
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h1 hu1, (Nat.le_of_dvd hu1 h1).trans huU⟩,
           Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h2 hu1, (Nat.le_of_dvd hu1 h2).trans huU⟩,
             Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h3 hu1, (Nat.le_of_dvd hu1 h3).trans huU⟩⟩⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only at heq
        have hp₁ : x₁.2.1 * x₁.2.2.1 * x₁.2.2.2 = x₁.1 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
        have hp₂ : x₂.2.1 * x₂.2.2.1 * x₂.2.2.2 = x₂.1 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2
        have hfst : x₁.1 = x₂.1 := by rw [← hp₁, ← hp₂, heq]
        exact Sigma.ext hfst (heq_of_eq heq)
    refine hle_B3.trans (le_of_eq ?_)
    dsimp only [B3]
    rw [Finset.sum_product]
    -- Factor triple product sum directly.
    calc
      (∑ d1 ∈ Finset.Icc 1 U, ∑ p ∈ (Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U),
          (1 / (d1 : ℝ)) * ((1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))))
        = (∑ d1 ∈ Finset.Icc 1 U, (1 / (d1 : ℝ))) *
            (∑ p ∈ (Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U),
              (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d1 _ => (Finset.mul_sum _ _ _).symm
      _ = RHTower.Sieve.invSum U *
            ((∑ d2 ∈ Finset.Icc 1 U, (1 / (d2 : ℝ))) *
              (∑ d3 ∈ Finset.Icc 1 U, (1 / (d3 : ℝ)))) := by
          congr 1
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d2 _ => by
            dsimp only
            exact (Finset.mul_sum _ _ _).symm
      _ = (RHTower.Sieve.invSum U) ^ (3 : ℕ) := by
          change RHTower.Sieve.invSum U *
            (RHTower.Sieve.invSum U * RHTower.Sieve.invSum U) = _
          ring
  · -- Unweighted count `∑_{1 ≤ u ≤ U} τ_3(u) ≤ U · H_U^2` via fiber `1 ≤ d₃ ≤ U / (d₁ d₂)`.
    let F23 := ((Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U)).sigma
      (fun p => Finset.Icc 1 (U / (p.1 * p.2)))
    have hcard_eq :
        ((Finset.Icc 1 U).sigma threeFactorTuples).card = F23.card := by
      refine Finset.card_bij'
        (fun x _ => ⟨(x.2.1, x.2.2.1), x.2.2.2⟩)
        (fun y _ => ⟨y.1.1 * y.1.2 * y.2, (y.1.1, y.1.2, y.2)⟩)
        ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨huIcc, ht3⟩
        rcases Finset.mem_Icc.mp huIcc with ⟨hu1, huU⟩
        rcases Finset.mem_filter.mp ht3 with ⟨hmem, hprod⟩
        rcases Finset.mem_product.mp hmem with ⟨hd1, hm2⟩
        rcases Finset.mem_product.mp hm2 with ⟨hd2, hd3⟩
        have h1 : x.2.1 ∣ x.1 := (Nat.mem_divisors.mp hd1).1
        have h2 : x.2.2.1 ∣ x.1 := (Nat.mem_divisors.mp hd2).1
        have h3 : x.2.2.2 ∣ x.1 := (Nat.mem_divisors.mp hd3).1
        have hd1_pos : 0 < x.2.1 := Nat.pos_of_dvd_of_pos h1 hu1
        have hd2_pos : 0 < x.2.2.1 := Nat.pos_of_dvd_of_pos h2 hu1
        have hd3_pos : 0 < x.2.2.2 := Nat.pos_of_dvd_of_pos h3 hu1
        refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hd1_pos, (Nat.le_of_dvd hu1 h1).trans huU⟩,
           Finset.mem_Icc.mpr ⟨hd2_pos, (Nat.le_of_dvd hu1 h2).trans huU⟩⟩,
          Finset.mem_Icc.mpr ⟨hd3_pos, ?_⟩⟩
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos hd1_pos hd2_pos)]
        calc
          x.2.2.2 * (x.2.1 * x.2.2.1) = x.2.1 * x.2.2.1 * x.2.2.2 := by ring
          _ = x.1 := hprod
          _ ≤ U := huU
      · intro y hy
        rcases Finset.mem_sigma.mp hy with ⟨hp, hd3⟩
        rcases Finset.mem_product.mp hp with ⟨hd1, hd2⟩
        rcases Finset.mem_Icc.mp hd1 with ⟨hd1_1, _⟩
        rcases Finset.mem_Icc.mp hd2 with ⟨hd2_1, _⟩
        rcases Finset.mem_Icc.mp hd3 with ⟨hd3_1, hd3_hi⟩
        let u := y.1.1 * y.1.2 * y.2
        have hu_pos : 0 < u := Nat.mul_pos (Nat.mul_pos hd1_1 hd2_1) hd3_1
        have hu_le : u ≤ U := by
          have := (Nat.le_div_iff_mul_le (Nat.mul_pos hd1_1 hd2_1)).mp hd3_hi
          calc
            u = y.2 * (y.1.1 * y.1.2) := by dsimp only [u]; ring
            _ ≤ U := this
        have hdiv : ∀ z : ℕ, z ∣ u → z ∈ u.divisors := fun z hz =>
          Nat.mem_divisors.mpr ⟨hz, hu_pos.ne'⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, rfl⟩⟩
        · exact hdiv y.1.1 ⟨y.1.2 * y.2, by dsimp only [u]; ring⟩
        · exact hdiv y.1.2 ⟨y.1.1 * y.2, by dsimp only [u]; ring⟩
        · exact hdiv y.2 ⟨y.1.1 * y.1.2, by dsimp only [u]; ring⟩
      · intro x hx
        have hprod : x.2.1 * x.2.2.1 * x.2.2.2 = x.1 :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        rcases x with ⟨u, a, b, c⟩
        dsimp only at hprod ⊢
        subst hprod
        rfl
      · intro y _
        rcases y with ⟨⟨a, b⟩, c⟩
        rfl
    have hnat : ∑ u ∈ Finset.Icc 1 U, (threeFactorTuples u).card = F23.card := by
      rw [← Finset.card_sigma, hcard_eq]
    have hcast :
        (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U), ((U / (p.1 * p.2) : ℕ) : ℝ) := by
      have h1 : (F23.card : ℝ) =
          ∑ p ∈ (Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U), ((U / (p.1 * p.2) : ℕ) : ℝ) := by
        dsimp only [F23]
        rw [Finset.card_sigma]
        push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        simp
      rw [← h1]
      exact_mod_cast hnat
    rw [hcast]
    calc
      ∑ p ∈ (Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U), ((U / (p.1 * p.2) : ℕ) : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 U) ×ˢ (Finset.Icc 1 U),
            (U : ℝ) * ((1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          have hp1 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h1).1
          have hp2 : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp h2).1
          have hdiv : ((U / (p.1 * p.2) : ℕ) : ℝ) ≤ (U : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
            rw [le_div_iff₀ (mul_pos hp1 hp2)]
            exact_mod_cast (Nat.div_mul_le_self U (p.1 * p.2))
          refine hdiv.trans (le_of_eq (by ring))
      _ = (U : ℝ) * (RHTower.Sieve.invSum U) ^ (2 : ℕ) := by
          rw [← Finset.mul_sum, Finset.sum_product]
          congr 1
          calc
            (∑ d1 ∈ Finset.Icc 1 U, ∑ d2 ∈ Finset.Icc 1 U,
                (1 / (d1 : ℝ)) * (1 / (d2 : ℝ)))
              = (∑ d1 ∈ Finset.Icc 1 U, (1 / (d1 : ℝ))) *
                  (∑ d2 ∈ Finset.Icc 1 U, (1 / (d2 : ℝ))) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun d1 _ => (Finset.mul_sum _ _ _).symm
            _ = (RHTower.Sieve.invSum U) ^ (2 : ℕ) := by
                change RHTower.Sieve.invSum U * RHTower.Sieve.invSum U = _
                ring

/-- **Step-Sensitive Coprime Affine Second Divisor Moment:**
for all `T, m, H ≥ 1` with `gcd(m, T) = 1` and `N_max = T + m H`,
`∑_{1 ≤ h ≤ H, m h ≠ T} τ(|T - m h|)^2 ≤ 4 H H_{N_max}^3 + 4 N_max^(3/4) H_{N_max}^2`. -/
theorem sum_coprimeAffine_divisor_sq_le
    {T m H : ℕ} (hT : 1 ≤ T) (_hm : 1 ≤ m) (hH : 1 ≤ H) (hcop : Nat.Coprime m T) :
    ∑ h ∈ (Finset.Icc 1 H).filter (fun h => m * h ≠ T),
        (((Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ))).divisors.card : ℝ) ^ 2) ≤
      4 * (H : ℝ) * (RHTower.Sieve.invSum (T + m * H)) ^ (3 : ℕ) +
        4 * ((T + m * H : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
          (RHTower.Sieve.invSum (T + m * H)) ^ (2 : ℕ) := by
  let Nmax : ℕ := T + m * H
  let U : ℕ := ⌊((Nmax : ℝ) ^ (3 / 4 : ℝ))⌋₊
  let Sh : Finset ℕ := (Finset.Icc 1 H).filter (fun h => m * h ≠ T)
  have hU_le_Nmax : U ≤ Nmax := by
    have hN1 : (1 : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast (show 1 ≤ Nmax by dsimp only [Nmax]; omega)
    have hrpow : (Nmax : ℝ) ^ (3 / 4 : ℝ) ≤ (Nmax : ℝ) := by
      calc
        (Nmax : ℝ) ^ (3 / 4 : ℝ) ≤ (Nmax : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (Nmax : ℝ) := Real.rpow_one _
    exact (Nat.floor_le_floor hrpow).trans (by rw [Nat.floor_natCast])
  have hU_rpow : (U : ℝ) ≤ (Nmax : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hu_le_U : ∀ u : ℕ, 1 ≤ u → u ^ 4 ≤ Nmax ^ 3 → u ≤ U := by
    intro u _ hu4
    refine Nat.le_floor ?_
    have huR : ((u : ℝ) ^ (4 : ℕ)) ≤ ((Nmax : ℝ) ^ (3 : ℕ)) := by exact_mod_cast hu4
    have hrp := Real.rpow_le_rpow (by positivity) huR (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hl : ((u : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (u : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg u)]
      norm_num
    have hr : ((Nmax : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) = (Nmax : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Nmax)]
      norm_num
    rwa [hl, hr] at hrp
  -- Apply `card_divisors_sq_le_four_mul_sum_threeFactorTuples` pointwise on `Sh` and swap sums.
  have hpt : ∀ h ∈ Sh,
      (((Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ))).divisors.card : ℝ) ^ 2) ≤
        4 * ∑ u ∈ Finset.Icc 1 U,
          if u ∣ Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ)) then
            ((threeFactorTuples u).card : ℝ)
          else 0 := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hhIcc, hne⟩
    rcases Finset.mem_Icc.mp hhIcc with ⟨hh1, hhH⟩
    let n := Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ))
    have hn_pos : 1 ≤ n := by dsimp only [n]; omega
    have hn_le : n ≤ Nmax := by
      dsimp only [n, Nmax]
      have hmh : m * h ≤ m * H := Nat.mul_le_mul_left m hhH
      omega
    have h4 := card_divisors_sq_le_four_mul_sum_threeFactorTuples hn_pos hn_le
    have h4R : ((n.divisors.card : ℝ) ^ 2) ≤
        4 * ∑ u ∈ n.divisors.filter (fun u => u ^ 4 ≤ Nmax ^ 3),
          ((threeFactorTuples u).card : ℝ) := by
      exact_mod_cast h4
    refine h4R.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hudiv, hu4⟩
    have hudvd : u ∣ n := (Nat.mem_divisors.mp hudiv).1
    have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hudvd hn_pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_le_U u hu1 hu4⟩, hudvd⟩
  have hfibre : ∀ u ∈ Finset.Icc 1 U,
      (((Sh.filter (fun h => u ∣ Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ)))).card : ℝ)) ≤
        (H : ℝ) / (u : ℝ) + 1 := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have huR_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
    let F := Sh.filter (fun h => u ∣ Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ)))
    by_cases hF : F.Nonempty
    · let h₀ := F.min' hF
      have hh₀_mem : h₀ ∈ F := Finset.min'_mem F hF
      have hh₀_dvd : u ∣ Int.natAbs ((T : ℤ) - ((m * h₀ : ℕ) : ℤ)) :=
        (Finset.mem_filter.mp hh₀_mem).2
      have hh₀_1 : 1 ≤ h₀ :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh₀_mem).1).1).1
      -- `u ∣ |T - m h₀|` and `gcd(m, T) = 1` imply `gcd(u, m) = 1`.
      have hcop_um : Nat.Coprime u m := by
        refine Nat.coprime_of_dvd' fun p hp hpu hpm => ?_
        have hpZ_u : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast hpu
        have hpZ_m : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
        have huZ : (u : ℤ) ∣ (T : ℤ) - ((m * h₀ : ℕ) : ℤ) := Int.dvd_natAbs.mp (by exact_mod_cast hh₀_dvd)
        have hpZ_diff : (p : ℤ) ∣ (T : ℤ) - (m : ℤ) * (h₀ : ℤ) := by
          simpa using dvd_trans hpZ_u huZ
        have hpZ_T : (p : ℤ) ∣ (T : ℤ) := by
          have := dvd_add hpZ_diff (dvd_mul_of_dvd_left hpZ_m (h₀ : ℤ))
          simpa using this
        have hpT : p ∣ T := Int.natCast_dvd_natCast.mp hpZ_T
        exact Nat.dvd_gcd hpm hpT |>.trans (by rw [hcop.gcd_eq_one])
      -- Inject `F` into `range (H / u + 1)` via `h ↦ (h - h₀) / u`.
      have hcard_le : F.card ≤ H / u + 1 := by
        rw [← Finset.card_range (H / u + 1)]
        refine Finset.card_le_card_of_injOn (fun h : ℕ => (h - h₀) / u) ?_ ?_
        · intro h hh
          have hhH : h ≤ H :=
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1).2
          have hsub_le : h - h₀ ≤ H := by omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le))
        · intro h₁ hh₁ h₂ hh₂ heq
          have hle₁ : h₀ ≤ h₁ := Finset.min'_le F h₁ hh₁
          have hle₂ : h₀ ≤ h₂ := Finset.min'_le F h₂ hh₂
          have hdvd_diff : ∀ h ∈ F, u ∣ (h - h₀) := by
            intro h hh
            have hle : h₀ ≤ h := Finset.min'_le F h hh
            have hd : u ∣ Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ)) :=
              (Finset.mem_filter.mp hh).2
            have huZ₁ : (u : ℤ) ∣ (T : ℤ) - (m : ℤ) * (h₀ : ℤ) := by
              simpa using (Int.dvd_natAbs.mp (by exact_mod_cast hh₀_dvd))
            have huZ₂ : (u : ℤ) ∣ (T : ℤ) - (m : ℤ) * (h : ℤ) := by
              simpa using (Int.dvd_natAbs.mp (by exact_mod_cast hd))
            have huZ_sub : (u : ℤ) ∣ (m : ℤ) * ((h - h₀ : ℕ) : ℤ) := by
              have hdiff := dvd_sub huZ₁ huZ₂
              have hrew : ((T : ℤ) - (m : ℤ) * (h₀ : ℤ)) - ((T : ℤ) - (m : ℤ) * (h : ℤ)) =
                  (m : ℤ) * ((h - h₀ : ℕ) : ℤ) := by
                rw [Nat.cast_sub hle]
                ring
              rwa [hrew] at hdiff
            have hnat_mul : u ∣ m * (h - h₀) := by
              exact Int.natCast_dvd_natCast.mp (by simpa using huZ_sub)
            exact hcop_um.dvd_of_dvd_mul_left hnat_mul
          have h1 : u * ((h₁ - h₀) / u) = h₁ - h₀ := Nat.mul_div_cancel' (hdvd_diff h₁ hh₁)
          have h2 : u * ((h₂ - h₀) / u) = h₂ - h₀ := Nat.mul_div_cancel' (hdvd_diff h₂ hh₂)
          dsimp only at heq
          have hsub_eq : h₁ - h₀ = h₂ - h₀ := by rw [← h1, ← h2, heq]
          omega
      have hdiv_le : ((H / u : ℕ) : ℝ) ≤ (H : ℝ) / (u : ℝ) := by
        rw [le_div_iff₀ huR_pos]
        exact_mod_cast (Nat.div_mul_le_self H u)
      have hcardR : (F.card : ℝ) ≤ ((H / u : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · change (F.card : ℝ) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
      positivity
  obtain ⟨hsum_inv, hsum_raw⟩ := sum_threeFactorTuples_bounds U
  have hinv_mono : RHTower.Sieve.invSum U ≤ RHTower.Sieve.invSum Nmax :=
    RHTower.Sieve.invSum_mono hU_le_Nmax
  have hinv_nn : 0 ≤ RHTower.Sieve.invSum U := RHTower.Sieve.invSum_nonneg U
  calc
    (∑ h ∈ Sh, (((Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ))).divisors.card : ℝ) ^ 2))
      ≤ ∑ h ∈ Sh, 4 * ∑ u ∈ Finset.Icc 1 U,
          if u ∣ Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ)) then
            ((threeFactorTuples u).card : ℝ)
          else 0 := Finset.sum_le_sum hpt
    _ = 4 * ∑ u ∈ Finset.Icc 1 U,
          ((threeFactorTuples u).card : ℝ) *
            (((Sh.filter (fun h =>
                u ∣ Int.natAbs ((T : ℤ) - ((m * h : ℕ) : ℤ)))).card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 4 * ∑ u ∈ Finset.Icc 1 U,
          ((threeFactorTuples u).card : ℝ) * ((H : ℝ) / (u : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hfibre u hu) (Nat.cast_nonneg _)
    _ = 4 * (H : ℝ) *
          (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ) / (u : ℝ)) +
        4 * (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ)) := by
        have hsplit : ∀ u ∈ Finset.Icc 1 U,
            ((threeFactorTuples u).card : ℝ) * ((H : ℝ) / (u : ℝ) + 1) =
              (H : ℝ) * (((threeFactorTuples u).card : ℝ) / (u : ℝ)) +
                ((threeFactorTuples u).card : ℝ) := fun u _ => by ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ 4 * (H : ℝ) * (RHTower.Sieve.invSum Nmax) ^ (3 : ℕ) +
        4 * (Nmax : ℝ) ^ (3 / 4 : ℝ) * (RHTower.Sieve.invSum Nmax) ^ (2 : ℕ) := by
        have hterm1 : (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ) / (u : ℝ)) ≤
            (RHTower.Sieve.invSum Nmax) ^ (3 : ℕ) :=
          hsum_inv.trans (pow_le_pow_left₀ hinv_nn hinv_mono 3)
        have hterm2 : (∑ u ∈ Finset.Icc 1 U, ((threeFactorTuples u).card : ℝ)) ≤
            (Nmax : ℝ) ^ (3 / 4 : ℝ) * (RHTower.Sieve.invSum Nmax) ^ (2 : ℕ) :=
          hsum_raw.trans (mul_le_mul hU_rpow (pow_le_pow_left₀ hinv_nn hinv_mono 2)
            (pow_nonneg hinv_nn 2) (by positivity))
        have hH_nn : (0 : ℝ) ≤ 4 * (H : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hterm1 hH_nn]

/-- Telescoping reciprocal-square tail bound `∑_{P ≤ n ≤ T} 1 / n^2 ≤ 2 / P` for `P ≥ 2`. -/
private lemma sum_inv_sq_Icc_le_two_div {P T : ℕ} (hP : 2 ≤ P) :
    ∑ n ∈ Finset.Icc P T, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 / (P : ℝ) := by
  by_cases hPT : P ≤ T
  · obtain ⟨K, rfl⟩ : ∃ K, T = P + K := ⟨T - P, by omega⟩
    have htele : ∀ k : ℕ,
        ∑ n ∈ Finset.Icc P (P + k), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
          1 / ((P : ℝ) - 1) - 1 / ((P + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        simp
      | succ j ih =>
        rw [show P + (j + 1) = (P + j) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    have hpt : ∀ n ∈ Finset.Icc P (P + K),
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
        have := (Finset.mem_Icc.mp hn).1
        exact_mod_cast (hP.trans this)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos) ?_
      nlinarith
    calc
      ∑ n ∈ Finset.Icc P (P + K), (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc P (P + K), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = 1 / ((P : ℝ) - 1) - 1 / ((P + K : ℕ) : ℝ) := htele K
      _ ≤ 1 / ((P : ℝ) - 1) := by
          have : (0 : ℝ) ≤ 1 / ((P + K : ℕ) : ℝ) := by positivity
          linarith
      _ ≤ 2 / (P : ℝ) := by
          have hPR : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
  · rw [Finset.Icc_eq_empty hPT, Finset.sum_empty]
    positivity

/-- **Aggregate Repeated-Mark Square-Divisor Tail Bound:**
for all `T, X, P ≥ 2` and any finite prime pool `𝒫 ⊆ [P, T]` with `p ∤ T` and `p^8 ≤ T`,
`∑_{p ∈ 𝒫} ∑_{1 ≤ h ≤ ⌊X / p^2⌋, p^2 h ≠ T} τ(p^2 h) τ(|T - p^2 h|) ≤ (24 (T + X) / P) (1 + H_{T + X})^3`. -/
theorem sum_repeatedMarkSquare_divisor_mul_le
    {T X P : ℕ} (hT : 2 ≤ T) (_hX : 2 ≤ X) (hP : 2 ≤ P)
    (pool : Finset ℕ) (hsub : pool ⊆ Finset.Icc P T)
    (hpool : ∀ p ∈ pool, p.Prime ∧ ¬ (p ∣ T) ∧ p ^ 8 ≤ T) :
    ∑ p ∈ pool,
        ∑ h ∈ (Finset.Icc 1 (X / p ^ 2)).filter (fun h => p ^ 2 * h ≠ T),
          (((p ^ 2 * h).divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ)) ≤
      (24 * ((T + X : ℕ) : ℝ) / (P : ℝ)) *
        (1 + RHTower.Sieve.invSum (T + X)) ^ (3 : ℕ) := by
  let L : ℝ := 1 + RHTower.Sieve.invSum (T + X)
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    linarith [RHTower.Sieve.invSum_nonneg (T + X)]
  have hper_p : ∀ p ∈ pool,
      (∑ h ∈ (Finset.Icc 1 (X / p ^ 2)).filter (fun h => p ^ 2 * h ≠ T),
        (((p ^ 2 * h).divisors.card : ℝ) *
          ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ))) ≤
      12 * ((T + X : ℕ) : ℝ) * L ^ (3 : ℕ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
    intro p hp
    rcases hpool p hp with ⟨hprime, hndvd, hp8⟩
    let Hp : ℕ := X / p ^ 2
    rcases Nat.eq_zero_or_pos Hp with hHp0 | hHp
    · have hemp : (Finset.Icc 1 Hp).filter (fun h => p ^ 2 * h ≠ T) = ∅ := by
        rw [hHp0]
        simp
      change ∑ h ∈ (Finset.Icc 1 Hp).filter (fun h => p ^ 2 * h ≠ T), _ ≤ _
      rw [hemp, Finset.sum_empty]
      positivity
    · -- `τ(p^2 h) ≤ τ(p^2) τ(h) = 3 τ(h)`.
      have htau_p2 : (p ^ 2).divisors.card = 3 := by
        rw [Nat.divisors_prime_pow hprime 2, Finset.card_map, Finset.card_range]
      have hsubmult : ∀ h : ℕ, ((p ^ 2 * h).divisors.card : ℝ) ≤ 3 * (h.divisors.card : ℝ) := by
        intro h
        have h1 := card_divisors_mul_le (p ^ 2) h
        rw [htau_p2] at h1
        exact_mod_cast h1
      let Sh := (Finset.Icc 1 Hp).filter (fun h => p ^ 2 * h ≠ T)
      have hpull :
          (∑ h ∈ Sh, (((p ^ 2 * h).divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ))) ≤
          3 * ∑ h ∈ Sh, ((h.divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ => ?_
        calc
          ((p ^ 2 * h).divisors.card : ℝ) *
              ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ)
            ≤ (3 * (h.divisors.card : ℝ)) *
                ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ) :=
              mul_le_mul_of_nonneg_right (hsubmult h) (Nat.cast_nonneg _)
          _ = 3 * ((h.divisors.card : ℝ) *
                ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ)) := by ring
      have hcs := sum_mul_le_sqrt_mul_sqrt Sh
        (fun h => (h.divisors.card : ℝ))
        (fun h => ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
        have := hprime.two_le; positivity
      have hHp_le : (Hp : ℝ) ≤ ((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by
        rw [le_div_iff₀ hp2_pos]
        have hnat : Hp * p ^ 2 ≤ T + X :=
          (Nat.div_mul_le_self X (p ^ 2)).trans (Nat.le_add_left X T)
        exact_mod_cast hnat
      have hNp_le : T + p ^ 2 * Hp ≤ T + X :=
        Nat.add_le_add_left (Nat.mul_div_le X (p ^ 2)) T
      have hHp_le_TX : Hp ≤ T + X :=
        (Nat.div_le_self X (p ^ 2)).trans (Nat.le_add_left X T)
      have hinv_Hp : RHTower.Sieve.invSum Hp ≤ L := by
        dsimp only [L]
        linarith [RHTower.Sieve.invSum_mono hHp_le_TX]
      have hinv_Np : RHTower.Sieve.invSum (T + p ^ 2 * Hp) ≤ L := by
        dsimp only [L]
        linarith [RHTower.Sieve.invSum_mono hNp_le]
      have hmom1 : ∑ h ∈ Sh, (h.divisors.card : ℝ) ^ 2 ≤
          (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by
        have h1 : ∑ h ∈ Sh, (h.divisors.card : ℝ) ^ 2 ≤
            ∑ h ∈ Finset.Icc 1 Hp, (h.divisors.card : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        refine h1.trans ((RHTower.Sieve.sum_card_divisors_sq_le Hp).trans ?_)
        exact mul_le_mul hHp_le
          (pow_le_pow_left₀ (RHTower.Sieve.invSum_nonneg _) hinv_Hp 3)
          (pow_nonneg (RHTower.Sieve.invSum_nonneg _) 3) (by positivity)
      have hcop_p2 : Nat.Coprime (p ^ 2) T := (hprime.coprime_iff_not_dvd.mpr hndvd).pow_left 2
      have hp2_rpow_le : (p : ℝ) ^ 2 ≤ ((T + X : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have hp8_TX : ((p : ℝ) ^ (8 : ℕ)) ≤ ((T + X : ℕ) : ℝ) := by
          have : p ^ 8 ≤ T + X := hp8.trans (Nat.le_add_right T X)
          exact_mod_cast this
        have hrp := Real.rpow_le_rpow (by positivity) hp8_TX (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hl : ((p : ℝ) ^ (8 : ℕ)) ^ (1 / 4 : ℝ) = (p : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
            show ((8 : ℕ) : ℝ) * (1 / 4 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [hl] at hrp
      have hTX_34_le : ((T + p ^ 2 * Hp : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
          ((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by
        have h1 : ((T + p ^ 2 * Hp : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ ((T + X : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hNp_le) (by norm_num)
        refine h1.trans ?_
        rw [le_div_iff₀ hp2_pos]
        have hTX_pos : (0 : ℝ) < ((T + X : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < T + X by omega)
        calc
          ((T + X : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ 2
            ≤ ((T + X : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((T + X : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hp2_rpow_le (by positivity)
          _ = ((T + X : ℕ) : ℝ) ^ ((3 / 4 : ℝ) + (1 / 4 : ℝ)) := by
              rw [← Real.rpow_add hTX_pos]
          _ = ((T + X : ℕ) : ℝ) := by
              rw [show (3 / 4 : ℝ) + (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hmom2 :
          ∑ h ∈ Sh, (((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ) ^ 2) ≤
            8 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by
        have haff := sum_coprimeAffine_divisor_sq_le
          (by omega : 1 ≤ T) (by have := hprime.two_le; nlinarith : 1 ≤ p ^ 2) hHp hcop_p2
        have hL2_le_L3 : (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (2 : ℕ) ≤ L ^ (3 : ℕ) := by
          have h2 : (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (2 : ℕ) ≤ L ^ (2 : ℕ) :=
            pow_le_pow_left₀ (RHTower.Sieve.invSum_nonneg _) hinv_Np 2
          have h23 : L ^ (2 : ℕ) ≤ L ^ (3 : ℕ) := by nlinarith
          exact h2.trans h23
        have hL3_le : (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (3 : ℕ) ≤ L ^ (3 : ℕ) :=
          pow_le_pow_left₀ (RHTower.Sieve.invSum_nonneg _) hinv_Np 3
        refine haff.trans ?_
        have ht1 : 4 * (Hp : ℝ) * (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (3 : ℕ) ≤
            4 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by
          calc
            4 * (Hp : ℝ) * (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (3 : ℕ)
              = 4 * ((Hp : ℝ) * (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (3 : ℕ)) := by ring
            _ ≤ 4 * ((((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hHp_le hL3_le
                    (pow_nonneg (RHTower.Sieve.invSum_nonneg _) 3) (by positivity))
                  (by norm_num)
            _ = 4 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by ring
        have ht2 :
            4 * ((T + p ^ 2 * Hp : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
              (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (2 : ℕ) ≤
            4 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by
          calc
            4 * ((T + p ^ 2 * Hp : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
                (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (2 : ℕ)
              = 4 * (((T + p ^ 2 * Hp : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
                  (RHTower.Sieve.invSum (T + p ^ 2 * Hp)) ^ (2 : ℕ)) := by ring
            _ ≤ 4 * ((((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hTX_34_le hL2_le_L3
                    (pow_nonneg (RHTower.Sieve.invSum_nonneg _) 2) (by positivity))
                  (by norm_num)
            _ = 4 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by ring
        linarith
      -- Combine `hpull`, `hcs`, `hmom1`, `hmom2` using `√8 ≤ 4` (`3 * 4 = 12`).
      have hcs_bound :
          (∑ h ∈ Sh, ((h.divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ))) ≤
          4 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by
        let Aterm : ℝ := (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ)
        have hA_nn : 0 ≤ Aterm := by dsimp only [Aterm]; positivity
        have hprod :
            (∑ h ∈ Sh, (h.divisors.card : ℝ) ^ 2) *
              (∑ h ∈ Sh,
                (((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ) ^ 2)) ≤
            (4 * Aterm) ^ 2 := by
          have hm := mul_le_mul hmom1 hmom2
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA_nn
          have hrew : Aterm * (8 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ)) =
              8 * Aterm ^ 2 := by dsimp only [Aterm]; ring
          rw [hrew] at hm
          nlinarith [sq_nonneg Aterm]
        refine hcs.trans ?_
        calc
          Real.sqrt ((∑ h ∈ Sh, (h.divisors.card : ℝ) ^ 2) *
              (∑ h ∈ Sh,
                (((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ) ^ 2)))
            ≤ Real.sqrt ((4 * Aterm) ^ 2) := Real.sqrt_le_sqrt hprod
          _ = 4 * Aterm := Real.sqrt_sq (by positivity)
          _ = 4 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ) := by
              dsimp only [Aterm]; ring
      calc
        (∑ h ∈ Sh, (((p ^ 2 * h).divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ)))
          ≤ 3 * (4 * (((T + X : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * L ^ (3 : ℕ)) :=
            hpull.trans (mul_le_mul_of_nonneg_left hcs_bound (by norm_num))
        _ = 12 * ((T + X : ℕ) : ℝ) * L ^ (3 : ℕ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by ring
  calc
    ∑ p ∈ pool,
        ∑ h ∈ (Finset.Icc 1 (X / p ^ 2)).filter (fun h => p ^ 2 * h ≠ T),
          (((p ^ 2 * h).divisors.card : ℝ) *
            ((Int.natAbs ((T : ℤ) - ((p ^ 2 * h : ℕ) : ℤ))).divisors.card : ℝ))
      ≤ ∑ p ∈ pool, 12 * ((T + X : ℕ) : ℝ) * L ^ (3 : ℕ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) :=
        Finset.sum_le_sum hper_p
    _ = (12 * ((T + X : ℕ) : ℝ) * L ^ (3 : ℕ)) *
          ∑ p ∈ pool, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (12 * ((T + X : ℕ) : ℝ) * L ^ (3 : ℕ)) * (2 / (P : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_inv_sq_Icc_le_two_div hP)
    _ = (24 * ((T + X : ℕ) : ℝ) / (P : ℝ)) *
          (1 + RHTower.Sieve.invSum (T + X)) ^ (3 : ℕ) := by
        dsimp only [L]
        ring

#print axioms card_divisors_mul_le
#print axioms per_modulus_prime_power_multiplication_obstruction
#print axioms unrestricted_coprime_step_divisor_obstruction
#print axioms sum_root_properPrimePower_vonMangoldt_le
#print axioms sum_shifted_divisor_mul_le
#print axioms sum_divisor_targetUnitDeletion_le
#print axioms sum_largePrimeFactors_targetUnitDeletion_le
#print axioms sum_coprimeAffine_divisor_sq_le
#print axioms sum_repeatedMarkSquare_divisor_mul_le

end
end GaloisForLFunctions.Goldbach.Parity
