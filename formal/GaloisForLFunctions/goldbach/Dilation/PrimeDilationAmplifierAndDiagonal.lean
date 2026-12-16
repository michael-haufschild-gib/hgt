import GaloisForLFunctions.RHTower.MertensSecondRealVariable
import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic
import GaloisForLFunctions.RHTower.Sieve.HarmonicLogBound

/-!
# Möbius Prime-Dilation Amplifier, Product-Weighted Turán–Kubilius Variance, and Hyperbola Diagonal

This module formalizes the prime-dilation signed amplifier identity, the product-weighted
moving-pool Turán–Kubilius variance and its asymmetric vs symmetric Mertens limits, and the
four-factor hyperbola progression bound that pays the amplifier diagonal:

1. **Exact Möbius prime-dilation amplifier and `1 / s`-weighted Cauchy–dispersion bound**
   (`moebius_primeDilation_amplifier_eq`, `sq_moebius_primeDilation_residual_le`):
   - `∑_{1 ≤ r < T} μ(r) f(T - r) ω_𝒫(r) = - ∑_{p ∈ 𝒫} ∑_{1 ≤ s ≤ (T - 1) / p, p ∤ s} μ(s) f(T - p s)`;
   - `1 / s`-weighted Cauchy bounds the dilated residual square by `(∑_{1 ≤ s ≤ S} 1 / s)` times the
     full `𝒫 × 𝒫` sum of `s`-weighted covariances `Γ(p, q)` (diagonal plus off-diagonal).

2. **Product-weighted Turán–Kubilius variance and symmetric vs asymmetric Mertens behavior**
   (`abs_productWeighted_turanKubilius_variance_sub_le`, `tendsto_dualSubpowerBand_thetaSum`,
   `tendsto_asymmetricPool_thetaSum_atTop`):
   - for `4 X^2 ≤ T` and any finite prime set `𝒫` avoiding divisors of `T`,
     `|∑_{m, n ∈ (X, 2 X]} (ω_𝒫(T - m n) - H_𝒫)^2 - X^2 ∑_{p ∈ 𝒫} θ_p (1 - θ_p)|
       ≤ 8 X (#𝒫)^2`;
   - on symmetric subpower bands `exp(c_1 (log X)^α) < p ≤ exp(c_2 (log X)^α)`,
     `H_𝒫 → log(c_2 / c_1) < ∞` (variance barrier);
   - on the asymmetric punctured pool `(log X)^B < p ≤ exp((log X)^(1 / 4))`, `p ∤ T(X)`
     (`B ≥ 2`, `1 ≤ T(X) ≤ 6 X^2`), `H_𝒫 / log log X → 1 / 4` and `H_𝒫 → ∞`.

3. **Four-factor hyperbola progression bound for the amplifier diagonal**
   (`balancedProductCount_sq_le_tauFour`, `sum_tauFour_mod_prime_le`):
   `d_X(v)^2 ≤ τ(v)^2 ≤ τ_4(v)`, and for `N ≥ 1` and prime `p ∤ T`,
   `∑_{1 ≤ n ≤ N, n ≡ T (mod p)} τ_4(n) ≤ 4 (N / p) (1 + log N)^3 + 4 N^(3 / 4) (1 + log N)^3`.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset Filter ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius Classical Topology

noncomputable section
set_option autoImplicit false

/-! ## §1. Definitions and Elementary Interval-Residue Helpers -/

/-- Local product-hit probability `θ_p = (p - 1) / p^2` for a prime `p`. -/
def primeDilationTheta (p : ℕ) : ℝ :=
  ((p : ℝ) - 1) / (p : ℝ) ^ 2

/-- Product-weighted prime-hit expectation `H_𝒫 = ∑_{p ∈ 𝒫} θ_p`. -/
def primeDilationThetaSum (Pset : Finset ℕ) : ℝ :=
  ∑ p ∈ Pset, primeDilationTheta p

/-- Additive prime-divisor count `ω_𝒫(r) = ∑_{p ∈ 𝒫} 1_{p ∣ r}` restricted to `𝒫`. -/
def poolOmega (Pset : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ p ∈ Pset, if p ∣ r then (1 : ℝ) else 0

/-- Balanced product multiplicity `d_X(v) = #{(m, n) ∈ (X, 2 X]^2 : m n = v}`. -/
def balancedProductCount (X v : ℕ) : ℕ :=
  (((Finset.Ioc X (2 * X)) ×ˢ (Finset.Ioc X (2 * X))).filter
    (fun mn : ℕ × ℕ => mn.1 * mn.2 = v)).card

/-- Four-factor divisor multiplicity `τ_4(v) = #{((a, b), (c, d)) ∈ (v.divisors^2)^2 : a b c d = v}`. -/
def tauFour (v : ℕ) : ℕ :=
  (((v.divisors ×ˢ v.divisors) ×ˢ (v.divisors ×ˢ v.divisors)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 * q.1.2 * q.2.1 * q.2.2 = v)).card

private lemma sq_sum_mul_le_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2) =
        2 * ((∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ s, ∑ j ∈ s, (f i * g j) ^ 2) =
        (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ i ∈ s, ∑ j ∈ s, (f j * g i) ^ 2) =
        (∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ i ∈ s, ∑ j ∈ s, 2 * (f i * g j) * (f j * g i)) =
        2 * (∑ i ∈ s, f i * g i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]
    ring
  linarith

private lemma abs_moebius_le_one_real (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma card_Icc_dvd (N M : ℕ) (hM : 0 < M) :
    ((Finset.Icc 1 N).filter (fun k => M ∣ k)).card = N / M := by
  have hbij : ((Finset.Icc 1 N).filter (fun k => M ∣ k)).card =
      (Finset.Icc 1 (N / M)).card := by
    refine Finset.card_bij (fun k _ => k / M) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk with ⟨⟨hk1, hkN⟩, hMk⟩
      have hmul : M * (k / M) = k := Nat.mul_div_cancel' hMk
      have hq1 : 1 ≤ k / M := by
        by_contra h0
        have hz : k / M = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, mul_zero] at hmul; omega
      exact Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right hkN⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hk₂).2, heq]
    · intro q hq
      rw [Finset.mem_Icc] at hq
      refine ⟨M * q, ?_, Nat.mul_div_cancel_left q hM⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hM hq.1, ?_⟩,
        dvd_mul_right M q⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hM).mp hq.2
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_Ioc_dvd (B H M : ℕ) (hM : 0 < M) :
    ((Finset.Ioc B (B + H)).filter (fun k => M ∣ k)).card = (B + H) / M - B / M := by
  have hsub : (Finset.Icc 1 B).filter (fun k => M ∣ k) ⊆
      (Finset.Icc 1 (B + H)).filter (fun k => M ∣ k) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hMk⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkB⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkB.trans (Nat.le_add_right B H)⟩, hMk⟩
  have hsdiff :
      (Finset.Ioc B (B + H)).filter (fun k => M ∣ k) =
        ((Finset.Icc 1 (B + H)).filter (fun k => M ∣ k)) \
          ((Finset.Icc 1 B).filter (fun k => M ∣ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hM'⟩ => ⟨⟨⟨by omega, h2⟩, hM'⟩, fun ⟨_, hle⟩ _ => by omega⟩,
      fun ⟨⟨⟨h1, h2⟩, hM'⟩, hnot⟩ => ⟨⟨by by_contra hle; exact hnot ⟨h1, by omega⟩ hM', h2⟩, hM'⟩⟩
  rw [hsdiff, Finset.card_sdiff hsub, card_Icc_dvd (B + H) M hM, card_Icc_dvd B M hM]

/-- Exact residue count in any interval `(A, A + H]` modulo `M ≥ 1`: every residue class in
`ZMod M` occurs `(H : ℝ) / (M : ℝ) + η` times with `|η| ≤ 1`. -/
private lemma abs_card_Ioc_zmod_eq_sub_le (A H : ℕ) {M : ℕ} (hM : 1 ≤ M) (z₀ : ZMod M) :
    |((((Finset.Ioc A (A + H)).filter (fun n => (n : ZMod M) = z₀)).card : ℕ) : ℝ) -
        (H : ℝ) / (M : ℝ)| ≤ 1 := by
  haveI : NeZero M := ⟨(by omega : M ≠ 0)⟩
  let r : ℕ := z₀.val
  have hr_lt : r < M := ZMod.val_lt z₀
  let δ : ℕ := M - r
  have hmod_iff : ∀ n : ℕ, (n : ZMod M) = z₀ ↔ M ∣ (n + δ) := by
    intro n
    have hz : (n : ZMod M) = z₀ ↔ n % M = r := by
      rw [← ZMod.natCast_zmod_val z₀, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt hr_lt]
    rw [hz]
    constructor
    · intro hmod
      refine ⟨n / M + 1, ?_⟩
      have hdiv := (Nat.div_add_mod n M).symm
      dsimp only [δ]
      omega
    · rintro ⟨k, hk⟩
      have hdiv := (Nat.div_add_mod n M).symm
      have hmod_lt : n % M < M := Nat.mod_lt n hM
      have hrem_eq : n % M + δ = M * (k - n / M) := by
        have hk_ge : n / M ≤ k := by
          by_contra hlt
          have : M * k + M ≤ M * (n / M) := by
            have h1 : k + 1 ≤ n / M := by omega
            have hm := Nat.mul_le_mul_left M h1
            linarith
          dsimp only [δ] at hk
          omega
        rw [Nat.mul_sub_left_distrib]
        omega
      have h1 : k - n / M = 1 := by
        have hpos : 0 < n % M + δ := by dsimp only [δ]; omega
        have hlt2 : n % M + δ < M * 2 := by dsimp only [δ]; omega
        rw [hrem_eq] at hpos hlt2
        have hk1 : 1 ≤ k - n / M := by
          by_contra h0
          have hz0 : k - n / M = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz0, mul_zero] at hpos; omega
        have hk2 : k - n / M < 2 := (Nat.mul_lt_mul_left hM).mp hlt2
        omega
      rw [h1, mul_one] at hrem_eq
      dsimp only [δ] at hrem_eq
      omega
  have hbij :
      ((Finset.Ioc A (A + H)).filter (fun n => (n : ZMod M) = z₀)).card =
        ((Finset.Ioc (A + δ) (A + δ + H)).filter (fun m => M ∣ m)).card := by
    refine Finset.card_bij (fun n _ => n + δ) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnz⟩
      rcases Finset.mem_Ioc.mp hnI with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, (hmod_iff n).mp hnz⟩
    · intro n₁ _ n₂ _ heq; omega
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hMm⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨h1, h2⟩
      refine ⟨m - δ, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hmod_iff, show m - δ + δ = m by omega]
      exact hMm
  rw [hbij, card_Ioc_dvd (A + δ) H M hM]
  have hle_div : (A + δ) / M ≤ (A + δ + H) / M := Nat.div_le_div_right (Nat.le_add_right _ H)
  rw [Nat.cast_sub hle_div]
  have hf1 := _root_.RHTower.natDiv_frac_mem (N := A + δ + H) hM
  have hf2 := _root_.RHTower.natDiv_frac_mem (N := A + δ) hM
  have hsplit :
      ((((A + δ + H) / M : ℕ) : ℝ) - (((A + δ) / M : ℕ) : ℝ)) - (H : ℝ) / (M : ℝ) =
        (((A + δ : ℕ) : ℝ) / (M : ℝ) - (((A + δ) / M : ℕ) : ℝ)) -
          (((A + δ + H : ℕ) : ℝ) / (M : ℝ) - (((A + δ + H) / M : ℕ) : ℝ)) := by
    push_cast
    ring
  rw [hsplit, abs_le]
  constructor <;> linarith [hf1.1, hf1.2, hf2.1, hf2.2]

/-! ## §2. Exact Möbius Prime-Dilation Amplifier and `1 / s`-Weighted Cauchy–Dispersion Bound -/

/-- **Exact Möbius Prime-Dilation Amplifier Identity:**
`∑_{1 ≤ r ≤ T - 1} μ(r) f(T - r) ω_𝒫(r) = - ∑_{p ∈ 𝒫} ∑_{1 ≤ s ≤ (T - 1) / p, ¬(p ∣ s)} μ(s) f(T - p s)`. -/
theorem moebius_primeDilation_amplifier_eq
    {Pset : Finset ℕ} (hP : ∀ p ∈ Pset, p.Prime) {T : ℕ} (_hT : 1 ≤ T) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.Icc 1 (T - 1), (μ r : ℝ) * f (T - r) * poolOmega Pset r) =
      - ∑ p ∈ Pset,
          ∑ s ∈ (Finset.Icc 1 ((T - 1) / p)).filter (fun s => ¬ p ∣ s),
            (μ s : ℝ) * f (T - p * s) := by
  unfold poolOmega
  calc
    (∑ r ∈ Finset.Icc 1 (T - 1),
        (μ r : ℝ) * f (T - r) * ∑ p ∈ Pset, if p ∣ r then (1 : ℝ) else 0)
      = ∑ r ∈ Finset.Icc 1 (T - 1), ∑ p ∈ Pset,
          if p ∣ r then (μ r : ℝ) * f (T - r) else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    _ = ∑ p ∈ Pset, ∑ r ∈ (Finset.Icc 1 (T - 1)).filter (fun r => p ∣ r),
          (μ r : ℝ) * f (T - r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
    _ = - ∑ p ∈ Pset,
          ∑ s ∈ (Finset.Icc 1 ((T - 1) / p)).filter (fun s => ¬ p ∣ s),
            (μ s : ℝ) * f (T - p * s) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hprime : p.Prime := hP p hp
        have hreindex :
            (∑ r ∈ (Finset.Icc 1 (T - 1)).filter (fun r => p ∣ r), (μ r : ℝ) * f (T - r)) =
              ∑ s ∈ Finset.Icc 1 ((T - 1) / p), (μ (p * s) : ℝ) * f (T - p * s) := by
          refine (Finset.sum_nbij' (fun s => p * s) (fun r => r / p) ?_ ?_ ?_ ?_ ?_).symm
          · intro s hs
            rw [Finset.mem_Icc] at hs
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hprime.pos hs.1, ?_⟩, dvd_mul_right p s⟩
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hprime.pos).mp hs.2
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_Icc] at hr
            rcases hr with ⟨⟨hr1, hrT⟩, hpr⟩
            have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpr
            have hs1 : 1 ≤ r / p := by
              by_contra h0
              have hz : r / p = 0 := Nat.eq_zero_of_not_pos h0
              rw [hz, mul_zero] at hmul; omega
            exact Finset.mem_Icc.mpr ⟨hs1, Nat.div_le_div_right hrT⟩
          · intro s _; exact Nat.mul_div_cancel_left s hprime.pos
          · intro r hr; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2
          · intro _ _; rfl
        rw [hreindex, ← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hps : p ∣ s
        · rw [if_neg (not_not.mpr hps), neg_zero]
          have hnsq : ¬ Squarefree (p * s) := by
            intro hsq
            rcases hps with ⟨k, rfl⟩
            exact hprime.not_unit (hsq p ⟨k, by ring⟩)
          simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        · rw [if_pos hps]
          have hcop : Nat.Coprime p s := hprime.coprime_iff_not_dvd.mpr hps
          have hmu : μ (p * s) = - μ s := by
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hprime]
            ring
          rw [hmu]
          push_cast
          ring

/-- **`1 / s`-Weighted Cauchy–Dispersion Bound for the Prime-Dilation Residual:**
`(∑_{p ∈ 𝒫} ∑_{1 ≤ s ≤ S, ¬(p ∣ s)} μ(s) a_T(p, s))^2 ≤
  (∑_{1 ≤ s ≤ S} 1 / s) (∑_{p, q ∈ 𝒫} ∑_{1 ≤ s ≤ S, ¬(p ∣ s) ∧ ¬(q ∣ s)} s a_T(p, s) a_T(q, s))`. -/
theorem sq_moebius_primeDilation_residual_le
    (Pset : Finset ℕ) (S : ℕ) (aT : ℕ → ℕ → ℝ) :
    (∑ p ∈ Pset, ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s),
        (μ s : ℝ) * aT p s) ^ 2 ≤
      (∑ s ∈ Finset.Icc 1 S, 1 / (s : ℝ)) *
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s ∧ ¬ q ∣ s),
            (s : ℝ) * aT p s * aT q s) := by
  let B : ℕ → ℝ := fun s => ∑ p ∈ Pset, if ¬ p ∣ s then aT p s else 0
  have hswap :
      (∑ p ∈ Pset, ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s), (μ s : ℝ) * aT p s) =
        ∑ s ∈ Finset.Icc 1 S, (μ s : ℝ) * B s := by
    calc
      (∑ p ∈ Pset, ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s), (μ s : ℝ) * aT p s)
        = ∑ p ∈ Pset, ∑ s ∈ Finset.Icc 1 S, if ¬ p ∣ s then (μ s : ℝ) * aT p s else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ s ∈ Finset.Icc 1 S, ∑ p ∈ Pset, if ¬ p ∣ s then (μ s : ℝ) * aT p s else 0 :=
          Finset.sum_comm
      _ = ∑ s ∈ Finset.Icc 1 S, (μ s : ℝ) * B s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [B]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [hswap]
  have hweight :
      (∑ s ∈ Finset.Icc 1 S, (μ s : ℝ) * B s) =
        ∑ s ∈ Finset.Icc 1 S,
          ((μ s : ℝ) / Real.sqrt (s : ℝ)) * (Real.sqrt (s : ℝ) * B s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    have hsq_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    rw [div_mul_eq_mul_div, div_mul_eq_div_div, div_self hsq_ne, div_one]
    ring
  rw [hweight]
  refine (sq_sum_mul_le_real (Finset.Icc 1 S)
    (fun s => (μ s : ℝ) / Real.sqrt (s : ℝ))
    (fun s => Real.sqrt (s : ℝ) * B s)).trans ?_
  have h1 :
      (∑ s ∈ Finset.Icc 1 S, ((μ s : ℝ) / Real.sqrt (s : ℝ)) ^ 2) ≤
        ∑ s ∈ Finset.Icc 1 S, 1 / (s : ℝ) := by
    refine Finset.sum_le_sum fun s hs => ?_
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
    rw [div_pow, Real.sq_sqrt hs_pos.le]
    have hmu_sq : (μ s : ℝ) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      have hle := abs_moebius_le_one_real s
      nlinarith [abs_nonneg (μ s : ℝ)]
    exact div_le_div_of_nonneg_right hmu_sq hs_pos.le
  have h2 :
      (∑ s ∈ Finset.Icc 1 S, (Real.sqrt (s : ℝ) * B s) ^ 2) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s ∧ ¬ q ∣ s),
            (s : ℝ) * aT p s * aT q s := by
    have hstep_s : ∀ s ∈ Finset.Icc 1 S,
        (Real.sqrt (s : ℝ) * B s) ^ 2 =
          ∑ p ∈ Pset, ∑ q ∈ Pset,
            if ¬ p ∣ s ∧ ¬ q ∣ s then (s : ℝ) * aT p s * aT q s else 0 := by
      intro s hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      rw [mul_pow, Real.sq_sqrt hs_pos.le, sq (B s)]
      dsimp only [B]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hp : ¬ p ∣ s <;> by_cases hq : ¬ q ∣ s <;> simp [hp, hq, mul_assoc]
    rw [Finset.sum_congr rfl hstep_s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## §3. Product-Weighted Turán–Kubilius Variance & Symmetric vs Asymmetric Mertens Limits -/

private lemma abs_card_Ioc_coprime_prime_sub_le (X : ℕ) {p : ℕ} (hp : p.Prime) :
    |((((Finset.Ioc X (2 * X)).filter (fun m => ¬ p ∣ m)).card : ℕ) : ℝ) -
        (X : ℝ) * (1 - 1 / (p : ℝ))| ≤ 1 := by
  have h2X : 2 * X = X + X := by ring
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Ioc X (X + X))
    (p := fun m => (m : ZMod p) = 0)
  have hcard_Ioc : (Finset.Ioc X (X + X)).card = X := by rw [Nat.card_Ioc]; omega
  have hfilt_eq :
      (Finset.Ioc X (2 * X)).filter (fun m => ¬ p ∣ m) =
        (Finset.Ioc X (X + X)).filter (fun m => ¬ (m : ZMod p) = 0) := by
    rw [h2X]
    ext m
    simp [ZMod.natCast_eq_zero_iff]
  have hz := abs_card_Ioc_zmod_eq_sub_le X X hp.pos (0 : ZMod p)
  have hnat : ((Finset.Ioc X (X + X)).filter (fun m => (m : ZMod p) = 0)).card +
      ((Finset.Ioc X (2 * X)).filter (fun m => ¬ p ∣ m)).card = X := by
    rw [hfilt_eq]
    omega
  have hcast : (((((Finset.Ioc X (X + X)).filter (fun m => (m : ZMod p) = 0)).card +
      ((Finset.Ioc X (2 * X)).filter (fun m => ¬ p ∣ m)).card : ℕ)) : ℝ) = (X : ℝ) :=
    congrArg (fun k : ℕ => (k : ℝ)) hnat
  push_cast at hcast
  have hdiff :
      ((((Finset.Ioc X (2 * X)).filter (fun m => ¬ p ∣ m)).card : ℕ) : ℝ) -
        (X : ℝ) * (1 - 1 / (p : ℝ)) =
      - (((((Finset.Ioc X (X + X)).filter (fun m => (m : ZMod p) = 0)).card : ℕ) : ℝ) -
          (X : ℝ) / (p : ℝ)) := by
    linarith [hcast, show (X : ℝ) * (1 - 1 / (p : ℝ)) = (X : ℝ) - (X : ℝ) / (p : ℝ) by ring]
  rw [hdiff, abs_neg]
  exact hz

private lemma abs_card_Ioc_coprime_pq_sub_le (X : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    |((((Finset.Ioc X (2 * X)).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m)).card : ℕ) : ℝ) -
        (X : ℝ) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ)))| ≤ 3 := by
  let S := Finset.Ioc X (X + X)
  have h2X : 2 * X = X + X := by ring
  let A := S.filter (fun m => (m : ZMod p) = 0)
  let B := S.filter (fun m => (m : ZMod q) = 0)
  have hp_cop_q : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hAB_inter : A ∩ B = S.filter (fun m => (m : ZMod (p * q)) = 0) := by
    ext m
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, ZMod.natCast_eq_zero_iff]
    refine ⟨fun ⟨⟨hm, hpm⟩, _, hqm⟩ => ⟨hm, hp_cop_q.mul_dvd_of_dvd_of_dvd hpm hqm⟩,
      fun ⟨hm, hpqm⟩ => ⟨⟨hm, dvd_trans (dvd_mul_right p q) hpqm⟩,
        ⟨hm, dvd_trans (dvd_mul_left q p) hpqm⟩⟩⟩
  have hfilt_eq :
      (Finset.Ioc X (2 * X)).filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m) = S \ (A ∪ B) := by
    rw [h2X]
    ext m
    simp only [S, A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      ZMod.natCast_eq_zero_iff]
    tauto
  have hAB_sub : A ∪ B ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_union := Finset.card_union_add_card_inter A B
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hAB_sub
  have hcard_S : S.card = X := by dsimp only [S]; rw [Nat.card_Ioc]; omega
  have hnat : (S \ (A ∪ B)).card + (A.card + B.card) = X + (A ∩ B).card := by omega
  have hcast : ((((S \ (A ∪ B)).card + (A.card + B.card) : ℕ)) : ℝ) =
      (((X + (A ∩ B).card : ℕ)) : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) hnat
  push_cast at hcast
  have hzp := abs_card_Ioc_zmod_eq_sub_le X X hp.pos (0 : ZMod p)
  have hzq := abs_card_Ioc_zmod_eq_sub_le X X hq.pos (0 : ZMod q)
  have hzpq := abs_card_Ioc_zmod_eq_sub_le X X (Nat.mul_pos hp.pos hq.pos) (0 : ZMod (p * q))
  rw [← hAB_inter] at hzpq
  rw [hfilt_eq]
  have hexp :
      (X : ℝ) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ))) =
        (X : ℝ) - (X : ℝ) / (p : ℝ) - (X : ℝ) / (q : ℝ) + (X : ℝ) / ((p * q : ℕ) : ℝ) := by
    push_cast; ring
  have hdiff :
      (((S \ (A ∪ B)).card : ℕ) : ℝ) - (X : ℝ) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ))) =
        ((((A ∩ B).card : ℕ) : ℝ) - (X : ℝ) / ((p * q : ℕ) : ℝ)) -
          (((A.card : ℕ) : ℝ) - (X : ℝ) / (p : ℝ)) -
          (((B.card : ℕ) : ℝ) - (X : ℝ) / (q : ℝ)) := by
    dsimp only [A, B, S] at hcast ⊢
    linarith [hcast, hexp]
  rw [hdiff, abs_le]
  rw [abs_le] at hzp hzq hzpq
  constructor <;> linarith [hzp.1, hzp.2, hzq.1, hzq.2, hzpq.1, hzpq.2]

private lemma abs_productHit_prime_sub_le {X T p : ℕ}
    (hTX : 4 * X ^ 2 ≤ T) (hp : p.Prime) (hpT : ¬ p ∣ T) :
    |(((((Finset.Ioc X (2 * X)) ×ˢ (Finset.Ioc X (2 * X))).filter
          (fun mn : ℕ × ℕ => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
        (X : ℝ) ^ 2 * primeDilationTheta p| ≤ 2 * (X : ℝ) := by
  let I := Finset.Ioc X (2 * X)
  have h2X : 2 * X = X + X := by ring
  have hdvd_iff : ∀ m ∈ I, ∀ n ∈ I,
      p ∣ (T - m * n) ↔ ¬ p ∣ m ∧ (m : ZMod p) * (n : ZMod p) = (T : ZMod p) := by
    intro m hm n hn
    have hm_le : m ≤ 2 * X := (Finset.mem_Ioc.mp hm).2
    have hn_le : n ≤ 2 * X := (Finset.mem_Ioc.mp hn).2
    have hmn_le : m * n ≤ T := (Nat.mul_le_mul hm_le hn_le).trans (by linarith)
    have hcast_eq : ((T - m * n : ℕ) : ZMod p) = (T : ZMod p) - (m : ZMod p) * (n : ZMod p) := by
      rw [Nat.cast_sub hmn_le, Nat.cast_mul]
    rw [← ZMod.natCast_eq_zero_iff, hcast_eq, sub_eq_zero, eq_comm]
    refine ⟨fun heq => ⟨?_, heq⟩, fun ⟨_, heq⟩ => heq⟩
    intro hpm
    have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
    rw [hm0, zero_mul] at heq
    exact hpT ((ZMod.natCast_eq_zero_iff T p).mp heq.symm)
  have hcard_sum :
      ((((I ×ˢ I).filter (fun mn : ℕ × ℕ => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) =
        ∑ m ∈ I.filter (fun m => ¬ p ∣ m),
          (((I.filter (fun n => (m : ZMod p) * (n : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ) := by
    have hnat :
        ((I ×ˢ I).filter (fun mn : ℕ × ℕ => p ∣ (T - mn.1 * mn.2))).card =
          ∑ m ∈ I.filter (fun m => ¬ p ∣ m),
            (I.filter (fun n => (m : ZMod p) * (n : ZMod p) = (T : ZMod p))).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases hpm : ¬ p ∣ m
      · rw [if_pos hpm, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        by_cases hcong : (m : ZMod p) * (n : ZMod p) = (T : ZMod p)
        · rw [if_pos ((hdvd_iff m hm n hn).mpr ⟨hpm, hcong⟩), if_pos hcong]
        · rw [if_neg (fun h => hcong ((hdvd_iff m hm n hn).mp h).2), if_neg hcong]
      · rw [if_neg hpm]
        refine Finset.sum_eq_zero fun n hn => if_neg fun h => hpm ((hdvd_iff m hm n hn).mp h).1
    exact_mod_cast hnat
  rw [hcard_sum]
  let Mset := I.filter (fun m => ¬ p ∣ m)
  have hrow : ∀ m ∈ Mset,
      |(((I.filter (fun n => (m : ZMod p) * (n : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ) -
          (X : ℝ) / (p : ℝ)| ≤ 1 := by
    intro m hm
    have hnp : ¬ p ∣ m := (Finset.mem_filter.mp hm).2
    have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    have hu : IsUnit (m : ZMod p) := (ZMod.isUnit_iff_coprime m p).mpr hcop
    obtain ⟨u, hu_eq⟩ := hu
    have hfeq : I.filter (fun n => (m : ZMod p) * (n : ZMod p) = (T : ZMod p)) =
        (Finset.Ioc X (X + X)).filter (fun n => (n : ZMod p) = (↑u⁻¹ : ZMod p) * (T : ZMod p)) := by
      dsimp only [I]
      rw [h2X]
      ext n
      simp only [Finset.mem_filter, ← hu_eq]
      refine ⟨fun ⟨hn, heq⟩ => ⟨hn, ?_⟩, fun ⟨hn, heq⟩ => ⟨hn, ?_⟩⟩
      · calc
          (n : ZMod p) = (↑u⁻¹ : ZMod p) * ((u : ZMod p) * (n : ZMod p)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (↑u⁻¹ : ZMod p) * (T : ZMod p) := by rw [heq]
      · rw [heq, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hfeq]
    exact abs_card_Ioc_zmod_eq_sub_le X X hp.pos _
  have hM_card_le : (Mset.card : ℝ) ≤ (X : ℝ) := by
    have hnat : Mset.card ≤ X :=
      (Finset.card_filter_le _ _).trans (by dsimp only [I]; rw [Nat.card_Ioc]; omega)
    exact_mod_cast hnat
  have herr1 :
      |(∑ m ∈ Mset, (((I.filter (fun n => (m : ZMod p) * (n : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ)) -
          (Mset.card : ℝ) * ((X : ℝ) / (p : ℝ))| ≤ (X : ℝ) := by
    have hconst : (Mset.card : ℝ) * ((X : ℝ) / (p : ℝ)) = ∑ _m ∈ Mset, (X : ℝ) / (p : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ m ∈ Mset,
          |(((I.filter (fun n => (m : ZMod p) * (n : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ) -
            (X : ℝ) / (p : ℝ)|
        ≤ ∑ _m ∈ Mset, (1 : ℝ) := Finset.sum_le_sum hrow
      _ = (Mset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) := hM_card_le
  have hM_approx := abs_card_Ioc_coprime_prime_sub_le X hp
  have hpR_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have htheta_eq :
      ((X : ℝ) * (1 - 1 / (p : ℝ))) * ((X : ℝ) / (p : ℝ)) =
        (X : ℝ) ^ 2 * primeDilationTheta p := by
    unfold primeDilationTheta
    field_simp [hp0]
  have herr2 :
      |(Mset.card : ℝ) * ((X : ℝ) / (p : ℝ)) - (X : ℝ) ^ 2 * primeDilationTheta p| ≤ (X : ℝ) := by
    rw [← htheta_eq, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (X : ℝ) / (p : ℝ))]
    have hXp : (X : ℝ) / (p : ℝ) ≤ (X : ℝ) := div_le_self (Nat.cast_nonneg X) hpR_ge1
    calc
      |(Mset.card : ℝ) - (X : ℝ) * (1 - 1 / (p : ℝ))| * ((X : ℝ) / (p : ℝ))
        ≤ 1 * (X : ℝ) := mul_le_mul hM_approx hXp (by positivity) zero_le_one
      _ = (X : ℝ) := one_mul _
  have htri := abs_sub_le
    (∑ m ∈ Mset, (((I.filter (fun n => (m : ZMod p) * (n : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ))
    ((Mset.card : ℝ) * ((X : ℝ) / (p : ℝ)))
    ((X : ℝ) ^ 2 * primeDilationTheta p)
  linarith

private lemma abs_productHit_pq_sub_le {X T p q : ℕ}
    (hTX : 4 * X ^ 2 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpT : ¬ p ∣ T) (hqT : ¬ q ∣ T) :
    |(((((Finset.Ioc X (2 * X)) ×ˢ (Finset.Ioc X (2 * X))).filter
          (fun mn : ℕ × ℕ => p ∣ (T - mn.1 * mn.2) ∧ q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
        (X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta q)| ≤ 4 * (X : ℝ) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX_pos
  · simp
  let I := Finset.Ioc X (2 * X)
  have h2X : 2 * X = X + X := by ring
  have hp_cop_q : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hdvd_iff : ∀ m ∈ I, ∀ n ∈ I,
      (p ∣ (T - m * n) ∧ q ∣ (T - m * n)) ↔
        (¬ p ∣ m ∧ ¬ q ∣ m) ∧
          (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)) := by
    intro m hm n hn
    have hm_le : m ≤ 2 * X := (Finset.mem_Ioc.mp hm).2
    have hn_le : n ≤ 2 * X := (Finset.mem_Ioc.mp hn).2
    have hmn_le : m * n ≤ T := (Nat.mul_le_mul hm_le hn_le).trans (by linarith)
    have hmul_iff : (p ∣ (T - m * n) ∧ q ∣ (T - m * n)) ↔ p * q ∣ (T - m * n) :=
      ⟨fun ⟨h1, h2⟩ => hp_cop_q.mul_dvd_of_dvd_of_dvd h1 h2,
       fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
    have hcast_eq :
        ((T - m * n : ℕ) : ZMod (p * q)) =
          (T : ZMod (p * q)) - (m : ZMod (p * q)) * (n : ZMod (p * q)) := by
      rw [Nat.cast_sub hmn_le, Nat.cast_mul]
    have hpq_zmod : p * q ∣ (T - m * n) ↔
        (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)) := by
      rw [← ZMod.natCast_eq_zero_iff, hcast_eq, sub_eq_zero, eq_comm]
    refine ⟨fun h => ⟨⟨?_, ?_⟩, hpq_zmod.mp (hmul_iff.mp h)⟩,
      fun ⟨_, h⟩ => hmul_iff.mpr (hpq_zmod.mpr h)⟩
    · intro hpm
      have hd1 : p ∣ T - m * n := h.1
      have hd2 : p ∣ m * n := dvd_mul_of_dvd_left hpm n
      have hdT : p ∣ T := by
        have hadd := dvd_add hd1 hd2
        rwa [Nat.sub_add_cancel hmn_le] at hadd
      exact hpT hdT
    · intro hqm
      have hd1 : q ∣ T - m * n := h.2
      have hd2 : q ∣ m * n := dvd_mul_of_dvd_left hqm n
      have hdT : q ∣ T := by
        have hadd := dvd_add hd1 hd2
        rwa [Nat.sub_add_cancel hmn_le] at hadd
      exact hqT hdT
  let Mset := I.filter (fun m => ¬ p ∣ m ∧ ¬ q ∣ m)
  have hcard_sum :
      ((((I ×ˢ I).filter
          (fun mn : ℕ × ℕ => p ∣ (T - mn.1 * mn.2) ∧ q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) =
        ∑ m ∈ Mset,
          (((I.filter
            (fun n => (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)))).card : ℕ) : ℝ) := by
    have hnat :
        ((I ×ˢ I).filter
            (fun mn : ℕ × ℕ => p ∣ (T - mn.1 * mn.2) ∧ q ∣ (T - mn.1 * mn.2))).card =
          ∑ m ∈ Mset,
            (I.filter
              (fun n => (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)))).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      dsimp only [Mset]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases hmpq : ¬ p ∣ m ∧ ¬ q ∣ m
      · rw [if_pos hmpq, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        by_cases hcong : (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q))
        · rw [if_pos ((hdvd_iff m hm n hn).mpr ⟨hmpq, hcong⟩), if_pos hcong]
        · rw [if_neg (fun h => hcong ((hdvd_iff m hm n hn).mp h).2), if_neg hcong]
      · rw [if_neg hmpq]
        refine Finset.sum_eq_zero fun n hn => if_neg fun h => hmpq ((hdvd_iff m hm n hn).mp h).1
    exact_mod_cast hnat
  rw [hcard_sum]
  have hrow : ∀ m ∈ Mset,
      |(((I.filter
          (fun n => (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)))).card : ℕ) : ℝ) -
          (X : ℝ) / ((p * q : ℕ) : ℝ)| ≤ 1 := by
    intro m hm
    rcases (Finset.mem_filter.mp hm).2 with ⟨hnp, hnq⟩
    have hcop : Nat.Coprime m (p * q) :=
      ((hp.coprime_iff_not_dvd.mpr hnp).symm).mul_right ((hq.coprime_iff_not_dvd.mpr hnq).symm)
    have hu : IsUnit (m : ZMod (p * q)) := (ZMod.isUnit_iff_coprime m (p * q)).mpr hcop
    obtain ⟨u, hu_eq⟩ := hu
    have hfeq :
        I.filter (fun n => (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q))) =
          (Finset.Ioc X (X + X)).filter
            (fun n => (n : ZMod (p * q)) = (↑u⁻¹ : ZMod (p * q)) * (T : ZMod (p * q))) := by
      dsimp only [I]
      rw [h2X]
      ext n
      simp only [Finset.mem_filter, ← hu_eq]
      refine ⟨fun ⟨hn, heq⟩ => ⟨hn, ?_⟩, fun ⟨hn, heq⟩ => ⟨hn, ?_⟩⟩
      · calc
          (n : ZMod (p * q)) = (↑u⁻¹ : ZMod (p * q)) * ((u : ZMod (p * q)) * (n : ZMod (p * q))) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (↑u⁻¹ : ZMod (p * q)) * (T : ZMod (p * q)) := by rw [heq]
      · rw [heq, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hfeq]
    exact abs_card_Ioc_zmod_eq_sub_le X X (Nat.mul_pos hp.pos hq.pos) _
  have hM_card_le : (Mset.card : ℝ) ≤ (X : ℝ) := by
    have hnat : Mset.card ≤ X :=
      (Finset.card_filter_le _ _).trans (by dsimp only [I]; rw [Nat.card_Ioc]; omega)
    exact_mod_cast hnat
  have herr1 :
      |(∑ m ∈ Mset,
          (((I.filter
            (fun n => (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)))).card : ℕ) : ℝ)) -
          (Mset.card : ℝ) * ((X : ℝ) / ((p * q : ℕ) : ℝ))| ≤ (X : ℝ) := by
    have hconst : (Mset.card : ℝ) * ((X : ℝ) / ((p * q : ℕ) : ℝ)) =
        ∑ _m ∈ Mset, (X : ℝ) / ((p * q : ℕ) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ m ∈ Mset,
          |(((I.filter
              (fun n => (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)))).card : ℕ) : ℝ) -
            (X : ℝ) / ((p * q : ℕ) : ℝ)|
        ≤ ∑ _m ∈ Mset, (1 : ℝ) := Finset.sum_le_sum hrow
      _ = (Mset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) := hM_card_le
  have hM_approx := abs_card_Ioc_coprime_pq_sub_le X hp hq hpq
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have htheta_eq :
      ((X : ℝ) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (q : ℝ)))) * ((X : ℝ) / ((p * q : ℕ) : ℝ)) =
        (X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta q) := by
    unfold primeDilationTheta
    push_cast
    field_simp [hp0, hq0]
  have hpq_ge1 : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hp.pos hq.pos
  have herr2 :
      |(Mset.card : ℝ) * ((X : ℝ) / ((p * q : ℕ) : ℝ)) -
          (X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta q)| ≤ 3 * (X : ℝ) := by
    rw [← htheta_eq, ← sub_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (X : ℝ) / ((p * q : ℕ) : ℝ))]
    have hXpq : (X : ℝ) / ((p * q : ℕ) : ℝ) ≤ (X : ℝ) :=
      div_le_self (Nat.cast_nonneg X) hpq_ge1
    exact mul_le_mul hM_approx hXpq (by positivity) (by positivity)
  have htri := abs_sub_le
    (∑ m ∈ Mset,
      (((I.filter
        (fun n => (m : ZMod (p * q)) * (n : ZMod (p * q)) = (T : ZMod (p * q)))).card : ℕ) : ℝ))
    ((Mset.card : ℝ) * ((X : ℝ) / ((p * q : ℕ) : ℝ)))
    ((X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta q))
  linarith

/-- **Product-Weighted Moving-Pool Turán–Kubilius Variance Estimate:**
for `4 X^2 ≤ T` and any finite set `𝒫` of primes not dividing `T`,
`|∑_{m, n ∈ (X, 2 X]} (ω_𝒫(T - m n) - H_𝒫)^2 - X^2 ∑_{p ∈ 𝒫} θ_p (1 - θ_p)| ≤ 8 X (#𝒫)^2`. -/
theorem abs_productWeighted_turanKubilius_variance_sub_le
    {X T : ℕ} (hTX : 4 * X ^ 2 ≤ T) {Pset : Finset ℕ}
    (hP : ∀ p ∈ Pset, p.Prime ∧ ¬ p ∣ T) :
    |(∑ m ∈ Finset.Ioc X (2 * X), ∑ n ∈ Finset.Ioc X (2 * X),
        (poolOmega Pset (T - m * n) - primeDilationThetaSum Pset) ^ 2) -
      (X : ℝ) ^ 2 * ∑ p ∈ Pset, primeDilationTheta p * (1 - primeDilationTheta p)| ≤
      8 * (X : ℝ) * (Pset.card : ℝ) ^ 2 := by
  let B := (Finset.Ioc X (2 * X)) ×ˢ (Finset.Ioc X (2 * X))
  have hB_card : (B.card : ℝ) = (X : ℝ) ^ 2 := by
    dsimp only [B]
    rw [Finset.card_product, Nat.card_Ioc, show 2 * X - X = X by omega]
    push_cast; ring
  have hpair_cov : ∀ p ∈ Pset, ∀ q ∈ Pset,
      |(∑ mn ∈ B,
          ((if p ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta p) *
            ((if q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta q)) -
        (if p = q then (X : ℝ) ^ 2 * (primeDilationTheta p * (1 - primeDilationTheta p)) else 0)| ≤
        8 * (X : ℝ) := by
    intro p hp q hq
    obtain ⟨hp_pr, hp_nd⟩ := hP p hp
    obtain ⟨hq_pr, hq_nd⟩ := hP q hq
    have hθp_01 : 0 ≤ primeDilationTheta p ∧ primeDilationTheta p ≤ 1 := by
      unfold primeDilationTheta
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      refine ⟨div_nonneg (by linarith) (sq_nonneg _), div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)⟩
    have hθq_01 : 0 ≤ primeDilationTheta q ∧ primeDilationTheta q ≤ 1 := by
      unfold primeDilationTheta
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      refine ⟨div_nonneg (by linarith) (sq_nonneg _), div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)⟩
    have hexpand :
        (∑ mn ∈ B,
            ((if p ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta p) *
              ((if q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta q)) =
          (((B.filter (fun mn => p ∣ (T - mn.1 * mn.2) ∧ q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
            primeDilationTheta q *
              (((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
            primeDilationTheta p *
              (((B.filter (fun mn => q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) +
            (X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta q) := by
      have hpt : ∀ mn : ℕ × ℕ,
          ((if p ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta p) *
            ((if q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta q) =
          (if p ∣ (T - mn.1 * mn.2) ∧ q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) -
            primeDilationTheta q * (if p ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) -
            primeDilationTheta p * (if q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) +
            primeDilationTheta p * primeDilationTheta q := by
        intro mn
        by_cases h1 : p ∣ (T - mn.1 * mn.2) <;> by_cases h2 : q ∣ (T - mn.1 * mn.2) <;>
          simp [h1, h2] <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hB_card]
    rw [hexpand]
    have hhit_p := abs_productHit_prime_sub_le hTX hp_pr hp_nd
    have hhit_q := abs_productHit_prime_sub_le hTX hq_pr hq_nd
    by_cases heq : p = q
    · subst heq
      rw [if_pos rfl]
      have hself : B.filter (fun mn => p ∣ (T - mn.1 * mn.2) ∧ p ∣ (T - mn.1 * mn.2)) =
          B.filter (fun mn => p ∣ (T - mn.1 * mn.2)) := by
        ext mn; simp
      rw [hself]
      have hdiff :
          ((((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              primeDilationTheta p * (((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              primeDilationTheta p * (((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) +
              (X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta p)) -
            (X : ℝ) ^ 2 * (primeDilationTheta p * (1 - primeDilationTheta p)) =
          (1 - 2 * primeDilationTheta p) *
            ((((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              (X : ℝ) ^ 2 * primeDilationTheta p) := by ring
      rw [hdiff, abs_mul]
      have h12 : |1 - 2 * primeDilationTheta p| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hθp_01.2], by linarith [hθp_01.1]⟩
      calc
        |1 - 2 * primeDilationTheta p| *
            |(((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              (X : ℝ) ^ 2 * primeDilationTheta p|
          ≤ 1 * (2 * (X : ℝ)) := mul_le_mul h12 hhit_p (abs_nonneg _) zero_le_one
        _ ≤ 8 * (X : ℝ) := by linarith [Nat.cast_nonneg X]
    · rw [if_neg heq, sub_zero]
      have hhit_pq := abs_productHit_pq_sub_le hTX hp_pr hq_pr heq hp_nd hq_nd
      have hdiff :
          ((((B.filter (fun mn => p ∣ (T - mn.1 * mn.2) ∧ q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              primeDilationTheta q * (((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              primeDilationTheta p * (((B.filter (fun mn => q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) +
              (X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta q)) =
          ((((B.filter (fun mn => p ∣ (T - mn.1 * mn.2) ∧ q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              (X : ℝ) ^ 2 * (primeDilationTheta p * primeDilationTheta q)) -
            primeDilationTheta q *
              ((((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
                (X : ℝ) ^ 2 * primeDilationTheta p) -
            primeDilationTheta p *
              ((((B.filter (fun mn => q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
                (X : ℝ) ^ 2 * primeDilationTheta q) := by ring
      rw [hdiff]
      rw [abs_le] at hhit_pq hhit_p hhit_q ⊢
      have hm1 : |primeDilationTheta q *
          ((((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
            (X : ℝ) ^ 2 * primeDilationTheta p)| ≤ 2 * (X : ℝ) := by
        rw [abs_mul, abs_of_nonneg hθq_01.1]
        have habs_p : |(((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
            (X : ℝ) ^ 2 * primeDilationTheta p| ≤ 2 * (X : ℝ) := abs_le.mpr hhit_p
        calc
          primeDilationTheta q * |(((B.filter (fun mn => p ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              (X : ℝ) ^ 2 * primeDilationTheta p|
            ≤ 1 * (2 * (X : ℝ)) := mul_le_mul hθq_01.2 habs_p (abs_nonneg _) zero_le_one
          _ = 2 * (X : ℝ) := one_mul _
      have hm2 : |primeDilationTheta p *
          ((((B.filter (fun mn => q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
            (X : ℝ) ^ 2 * primeDilationTheta q)| ≤ 2 * (X : ℝ) := by
        rw [abs_mul, abs_of_nonneg hθp_01.1]
        have habs_q : |(((B.filter (fun mn => q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
            (X : ℝ) ^ 2 * primeDilationTheta q| ≤ 2 * (X : ℝ) := abs_le.mpr hhit_q
        calc
          primeDilationTheta p * |(((B.filter (fun mn => q ∣ (T - mn.1 * mn.2))).card : ℕ) : ℝ) -
              (X : ℝ) ^ 2 * primeDilationTheta q|
            ≤ 1 * (2 * (X : ℝ)) := mul_le_mul hθp_01.2 habs_q (abs_nonneg _) zero_le_one
          _ = 2 * (X : ℝ) := one_mul _
      rw [abs_le] at hm1 hm2
      constructor <;> linarith [hhit_pq.1, hhit_pq.2, hm1.1, hm1.2, hm2.1, hm2.2]
  have hLHS_eq :
      (∑ m ∈ Finset.Ioc X (2 * X), ∑ n ∈ Finset.Ioc X (2 * X),
          (poolOmega Pset (T - m * n) - primeDilationThetaSum Pset) ^ 2) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          ∑ mn ∈ B,
            ((if p ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta p) *
              ((if q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta q) := by
    rw [← Finset.sum_product']
    have hsq_exp : ∀ mn ∈ B,
        (poolOmega Pset (T - mn.1 * mn.2) - primeDilationThetaSum Pset) ^ 2 =
          ∑ p ∈ Pset, ∑ q ∈ Pset,
            ((if p ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta p) *
              ((if q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta q) := by
      intro mn _
      unfold poolOmega primeDilationThetaSum
      rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hsq_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hRHS_eq :
      (X : ℝ) ^ 2 * ∑ p ∈ Pset, primeDilationTheta p * (1 - primeDilationTheta p) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          if p = q then (X : ℝ) ^ 2 * (primeDilationTheta p * (1 - primeDilationTheta p)) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_ite_eq Pset p, if_pos hp]
  rw [hLHS_eq, hRHS_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ p ∈ Pset,
        |(∑ q ∈ Pset,
            ∑ mn ∈ B,
              ((if p ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta p) *
                ((if q ∣ (T - mn.1 * mn.2) then (1 : ℝ) else 0) - primeDilationTheta q)) -
          ∑ q ∈ Pset,
            if p = q then (X : ℝ) ^ 2 * (primeDilationTheta p * (1 - primeDilationTheta p)) else 0|
      ≤ ∑ p ∈ Pset, ∑ q ∈ Pset, (8 * (X : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => hpair_cov p hp q hq)
    _ = 8 * (X : ℝ) * (Pset.card : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Unpunctured prime band `(L₁, L₂]` in `ℕ`. -/
def primeIntervalBand (L₁ L₂ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊L₂⌋₊).filter (fun p => p.Prime ∧ L₁ < (p : ℝ))

private lemma abs_primeIntervalBand_thetaSum_sub_primeRecip_le
    {L₁ L₂ : ℝ} (hL₁ : 1 ≤ L₁) (h12 : L₁ ≤ L₂) :
    |primeDilationThetaSum (primeIntervalBand L₁ L₂) -
        (_root_.RHTower.primeRecipSum ⌊L₂⌋₊ - _root_.RHTower.primeRecipSum ⌊L₁⌋₊)| ≤
      1 / (⌊L₁⌋₊ : ℝ) := by
  have hfloor1 : 1 ≤ ⌊L₁⌋₊ := (Nat.one_le_floor_iff L₁).mpr hL₁
  have hfloor_le : ⌊L₁⌋₊ ≤ ⌊L₂⌋₊ := Nat.floor_mono h12
  have hband_eq :
      primeIntervalBand L₁ L₂ =
        (Finset.Icc (⌊L₁⌋₊ + 1) ⌊L₂⌋₊).filter Nat.Prime := by
    unfold primeIntervalBand
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hgt_iff : L₁ < (p : ℝ) ↔ ⌊L₁⌋₊ + 1 ≤ p := by
      rw [Nat.add_one_le_iff, Nat.floor_lt (by linarith : 0 ≤ L₁)]
    rw [hgt_iff]
    exact ⟨fun ⟨⟨_, h2⟩, hp, h1⟩ => ⟨⟨h1, h2⟩, hp⟩,
      fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp, h1⟩⟩
  have hrecip_diff :
      _root_.RHTower.primeRecipSum ⌊L₂⌋₊ - _root_.RHTower.primeRecipSum ⌊L₁⌋₊ =
        ∑ p ∈ primeIntervalBand L₁ L₂, 1 / (p : ℝ) := by
    unfold _root_.RHTower.primeRecipSum _root_.RHTower.primeRecipWeight
    have hsub : Finset.Icc 0 ⌊L₁⌋₊ ⊆ Finset.Icc 0 ⌊L₂⌋₊ :=
      Finset.Icc_subset_Icc_right hfloor_le
    have hsdiff : Finset.Icc 0 ⌊L₂⌋₊ \ Finset.Icc 0 ⌊L₁⌋₊ =
        Finset.Icc (⌊L₁⌋₊ + 1) ⌊L₂⌋₊ := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    rw [← Finset.sum_sdiff hsub]
    have hcancel :
        (∑ x ∈ Finset.Icc 0 ⌊L₂⌋₊ \ Finset.Icc 0 ⌊L₁⌋₊, if x.Prime then (x : ℝ)⁻¹ else 0) +
          (∑ x ∈ Finset.Icc 0 ⌊L₁⌋₊, if x.Prime then (x : ℝ)⁻¹ else 0) -
          (∑ x ∈ Finset.Icc 0 ⌊L₁⌋₊, if x.Prime then (x : ℝ)⁻¹ else 0) =
        ∑ x ∈ Finset.Icc 0 ⌊L₂⌋₊ \ Finset.Icc 0 ⌊L₁⌋₊, if x.Prime then (x : ℝ)⁻¹ else 0 :=
      add_sub_cancel_right _ _
    rw [hcancel, hsdiff, hband_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by simp [one_div]
  rw [hrecip_diff]
  unfold primeDilationThetaSum primeDilationTheta
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ p ∈ primeIntervalBand L₁ L₂,
      ((p : ℝ) - 1) / (p : ℝ) ^ 2 - 1 / (p : ℝ) = -(1 / (p : ℝ) ^ 2) := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
    field_simp [hp0]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, abs_neg,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity), hband_eq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => by positivity).trans (_root_.RHTower.sum_inv_sq_tail_le hfloor1 ⌊L₂⌋₊)

/-- **Symmetric Dual-Subpower Band Variance Barrier:**
on `𝒫_X = {p prime : exp(c_1 (log X)^α) < p ≤ exp(c_2 (log X)^α)}` (`0 < c_1 < c_2`, `0 < α`),
`H_{𝒫_X}` converges to the finite constant `log(c_2 / c_1) < ∞`. -/
theorem tendsto_dualSubpowerBand_thetaSum {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hα : 0 < α) :
    Tendsto
      (fun X : ℕ =>
        primeDilationThetaSum
          (primeIntervalBand
            (Real.exp (c₁ * (Real.log (X : ℝ)) ^ α))
            (Real.exp (c₂ * (Real.log (X : ℝ)) ^ α))))
      atTop
      (𝓝 (Real.log (c₂ / c₁))) := by
  let L₁ : ℕ → ℝ := fun X => Real.exp (c₁ * (Real.log (X : ℝ)) ^ α)
  let L₂ : ℕ → ℝ := fun X => Real.exp (c₂ * (Real.log (X : ℝ)) ^ α)
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_top : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp hlog_top
  have hL₁_top : Tendsto L₁ atTop atTop :=
    Real.tendsto_exp_atTop.comp (hrpow_top.const_mul_atTop hc₁)
  have hL₂_top : Tendsto L₂ atTop atTop :=
    Real.tendsto_exp_atTop.comp (hrpow_top.const_mul_atTop (lt_trans hc₁ hc))
  have hm₁ := _root_.RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hL₁_top
  have hm₂ := _root_.RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hL₂_top
  have hdiff_m := hm₂.sub hm₁
  rw [sub_self] at hdiff_m
  have hrecip_lim :
      Tendsto (fun X : ℕ => _root_.RHTower.primeRecipSum ⌊L₂ X⌋₊ -
          _root_.RHTower.primeRecipSum ⌊L₁ X⌋₊)
        atTop (𝓝 (Real.log (c₂ / c₁))) := by
    have hadd := hdiff_m.add (tendsto_const_nhds (x := Real.log (c₂ / c₁)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with X hX
    dsimp only [Function.comp_def, L₁, L₂]
    have hlogX_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hr_pos : 0 < (Real.log (X : ℝ)) ^ α := Real.rpow_pos_of_pos hlogX_pos α
    have hc₂_pos : 0 < c₂ := lt_trans hc₁ hc
    rw [Real.log_exp, Real.log_exp,
      Real.log_mul hc₂_pos.ne' hr_pos.ne',
      Real.log_mul hc₁.ne' hr_pos.ne',
      Real.log_div hc₂_pos.ne' hc₁.ne']
    ring
  have htail_zero :
      Tendsto (fun X : ℕ =>
          primeDilationThetaSum (primeIntervalBand (L₁ X) (L₂ X)) -
            (_root_.RHTower.primeRecipSum ⌊L₂ X⌋₊ - _root_.RHTower.primeRecipSum ⌊L₁ X⌋₊))
        atTop (𝓝 0) := by
    have hinv_zero : Tendsto (fun X : ℕ => 1 / (⌊L₁ X⌋₊ : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hL₁_top))
    refine squeeze_zero_norm' ?_ hinv_zero
    filter_upwards [eventually_ge_atTop 3] with X hX
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    have hr_nn : 0 ≤ (Real.log (X : ℝ)) ^ α := Real.rpow_nonneg hlogX_nn α
    have hL₁_ge1 : 1 ≤ L₁ X := by
      dsimp only [L₁]
      exact Real.one_le_exp (mul_nonneg hc₁.le hr_nn)
    have h12 : L₁ X ≤ L₂ X := by
      dsimp only [L₁, L₂]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc.le hr_nn)
    rw [Real.norm_eq_abs]
    exact abs_primeIntervalBand_thetaSum_sub_primeRecip_le hL₁_ge1 h12
  simpa using htail_zero.add hrecip_lim

/-- Punctured asymmetric polylog-to-subpower prime pool
`{p prime : (log X)^B < p ≤ exp((log X)^(1 / 4)), ¬(p ∣ T)}`. -/
def asymmetricPrimePool (B : ℝ) (X T : ℕ) : Finset ℕ :=
  (primeIntervalBand ((Real.log (X : ℝ)) ^ B)
    (Real.exp ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ)))).filter (fun p => ¬ p ∣ T)

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {T : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ T) :
    (∏ p ∈ S, p) ∣ T := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
      rw [Finset.prod_insert hqs]
      have hq : q.Prime := hprime q (Finset.mem_insert_self q s)
      have hqT : q ∣ T := hdvd q (Finset.mem_insert_self q s)
      have hsT : (∏ p ∈ s, p) ∣ T :=
        ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hq (hprime p (Finset.mem_insert_of_mem hp))).mpr
            (fun hEq => hqs (hEq ▸ hp))
      exact hcop.mul_dvd_of_dvd_of_dvd hqT hsT

/-- **Asymmetric Polylog-to-Subpower Pool Divergence (`H_{𝒫_X} / log log X → 1 / 4` and `H_{𝒫_X} → ∞`):**
for every `B ≥ 2` and target sequence `1 ≤ T(X) ≤ 6 X^2`, `H_{𝒫_X}` grows asymptotically as
`(1 / 4) log log X` and diverges to `+∞`. -/
theorem tendsto_asymmetricPool_thetaSum_atTop
    {B : ℝ} (hB : 2 ≤ B) {T : ℕ → ℕ}
    (hT : ∀ᶠ X : ℕ in atTop, 1 ≤ T X ∧ T X ≤ 6 * X ^ 2) :
    Tendsto
      (fun X : ℕ =>
        primeDilationThetaSum (asymmetricPrimePool B X (T X)) /
          Real.log (Real.log (X : ℝ)))
      atTop (𝓝 (1 / 4 : ℝ)) ∧
    Tendsto
      (fun X : ℕ => primeDilationThetaSum (asymmetricPrimePool B X (T X)))
      atTop atTop := by
  let L₁ : ℕ → ℝ := fun X => (Real.log (X : ℝ)) ^ B
  let L₂ : ℕ → ℝ := fun X => Real.exp ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ))
  let W : ℕ → ℝ := fun X => Real.log (Real.log (X : ℝ))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_two hB
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto W atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hL₁_top : Tendsto L₁ atTop atTop := (tendsto_rpow_atTop hB_pos).comp hlog_top
  have hL₂_top : Tendsto L₂ atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_top)
  have hL_ord : ∀ᶠ X : ℕ in atTop, 1 ≤ L₁ X ∧ L₁ X ≤ L₂ X := by
    let c : ℝ := 1 / (8 * B)
    have hc_lt : c < 1 / 4 := by
      dsimp only [c]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    let d : ℝ := 1 / 4 - c
    have hd_pos : 0 < d := sub_pos.mpr hc_lt
    filter_upwards [hlog_top.eventually_ge_atTop 2,
      ((tendsto_rpow_atTop hd_pos).comp hlog_top).eventually_ge_atTop (8 * B ^ 2)]
      with X hLX hpow
    dsimp only [Function.comp_def] at hpow
    have hu_pos : 0 < Real.log (X : ℝ) := by linarith
    have hL₁_ge1 : 1 ≤ L₁ X := Real.one_le_rpow (by linarith) hB_pos.le
    have hlog_uc : c * Real.log (Real.log (X : ℝ)) ≤ (Real.log (X : ℝ)) ^ c := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos c)
      rw [Real.log_rpow hu_pos c] at h1
      linarith
    have hc_mul : (8 * B ^ 2) * c = B := by
      have h8B : 8 * B ≠ 0 := by positivity
      dsimp only [c]
      rw [mul_one_div, div_eq_iff h8B]
      ring
    have hBlog : B * Real.log (Real.log (X : ℝ)) ≤ (8 * B ^ 2) * (Real.log (X : ℝ)) ^ c := by
      have hm := mul_le_mul_of_nonneg_left hlog_uc (show 0 ≤ 8 * B ^ 2 by positivity)
      calc
        B * Real.log (Real.log (X : ℝ))
          = ((8 * B ^ 2) * c) * Real.log (Real.log (X : ℝ)) := by rw [hc_mul]
        _ = (8 * B ^ 2) * (c * Real.log (Real.log (X : ℝ))) := by ring
        _ ≤ (8 * B ^ 2) * (Real.log (X : ℝ)) ^ c := hm
    have hrpow_le : (8 * B ^ 2) * (Real.log (X : ℝ)) ^ c ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      calc
        (8 * B ^ 2) * (Real.log (X : ℝ)) ^ c
          ≤ (Real.log (X : ℝ)) ^ d * (Real.log (X : ℝ)) ^ c :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hu_pos.le c)
        _ = (Real.log (X : ℝ)) ^ (d + c) := (Real.rpow_add hu_pos d c).symm
        _ = (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
            congr 1
            dsimp only [d]
            ring
    refine ⟨hL₁_ge1, ?_⟩
    dsimp only [L₁, L₂]
    rw [Real.rpow_def_of_pos hu_pos B, mul_comm (Real.log (Real.log (X : ℝ))) B]
    exact Real.exp_le_exp.mpr (hBlog.trans hrpow_le)
  have hm₁ := _root_.RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hL₁_top
  have hm₂ := _root_.RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hL₂_top
  have hratio_unpunc :
      Tendsto
        (fun X : ℕ =>
          primeDilationThetaSum (primeIntervalBand (L₁ X) (L₂ X)) / W X)
        atTop (𝓝 (1 / 4 : ℝ)) := by
    have h1_zero :
        Tendsto (fun X : ℕ =>
            (_root_.RHTower.primeRecipSum ⌊L₂ X⌋₊ - Real.log (Real.log (L₂ X)) -
              (_root_.RHTower.primeRecipSum ⌊L₁ X⌋₊ - Real.log (Real.log (L₁ X)))) / W X)
          atTop (𝓝 0) := by
      have hnum := hm₂.sub hm₁
      rw [sub_self] at hnum
      exact hnum.div_atTop hloglog_top
    have h2_zero :
        Tendsto (fun X : ℕ =>
            (primeDilationThetaSum (primeIntervalBand (L₁ X) (L₂ X)) -
              (_root_.RHTower.primeRecipSum ⌊L₂ X⌋₊ - _root_.RHTower.primeRecipSum ⌊L₁ X⌋₊)) / W X)
          atTop (𝓝 0) := by
      have hnum : Tendsto (fun X : ℕ =>
          primeDilationThetaSum (primeIntervalBand (L₁ X) (L₂ X)) -
            (_root_.RHTower.primeRecipSum ⌊L₂ X⌋₊ - _root_.RHTower.primeRecipSum ⌊L₁ X⌋₊))
          atTop (𝓝 0) := by
        have hinv_zero : Tendsto (fun X : ℕ => 1 / (⌊L₁ X⌋₊ : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hL₁_top))
        refine squeeze_zero_norm' ?_ hinv_zero
        filter_upwards [hL_ord] with X ⟨hL₁_ge1, h12⟩
        rw [Real.norm_eq_abs]
        exact abs_primeIntervalBand_thetaSum_sub_primeRecip_le hL₁_ge1 h12
      exact hnum.div_atTop hloglog_top
    have hlogW_div_zero : Tendsto (fun X : ℕ => Real.log (W X) / W X) atTop (𝓝 0) := by
      have hbound_zero :
          Tendsto (fun X : ℕ => 2 / (W X) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hloglog_top)
      refine squeeze_zero_norm' ?_ hbound_zero
      filter_upwards [hloglog_top.eventually_ge_atTop 2] with X hWX
      have hW_pos : 0 < W X := by linarith
      have hW_nn : 0 ≤ Real.log (W X) := Real.log_nonneg (by linarith)
      have hhalf : (1 / 2 : ℝ) * Real.log (W X) ≤ (W X) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW_pos (1 / 2 : ℝ))
        rw [Real.log_rpow hW_pos (1 / 2 : ℝ)] at h1
        linarith
      have hW_split : W X = (W X) ^ (1 / 2 : ℝ) * (W X) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hW_pos]
        norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hW_nn hW_pos.le)]
      have h2le : Real.log (W X) ≤ 2 * (W X) ^ (1 / 2 : ℝ) := by linarith
      calc
        Real.log (W X) / W X
          ≤ (2 * (W X) ^ (1 / 2 : ℝ)) / W X := div_le_div_of_nonneg_right h2le hW_pos.le
        _ = (2 * (W X) ^ (1 / 2 : ℝ)) / ((W X) ^ (1 / 2 : ℝ) * (W X) ^ (1 / 2 : ℝ)) := by
            conv_lhs => rw [hW_split]
        _ = 2 / (W X) ^ (1 / 2 : ℝ) :=
            mul_div_mul_right 2 ((W X) ^ (1 / 2 : ℝ))
              (Real.rpow_pos_of_pos hW_pos (1 / 2 : ℝ)).ne'
    have hlogB_div_zero : Tendsto (fun X : ℕ => Real.log B / W X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hloglog_top
    have h3_lim :
        Tendsto (fun X : ℕ =>
            (Real.log (Real.log (L₂ X)) - Real.log (Real.log (L₁ X))) / W X)
          atTop (𝓝 (1 / 4 : ℝ)) := by
      have hcomb := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hlogB_div_zero).sub hlogW_div_zero
      rw [sub_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hlog_top.eventually_ge_atTop (Real.exp 2)] with X hLX
      have hexp2_gt1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
      have hu_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (lt_trans zero_lt_one hexp2_gt1) hLX
      have hW_ge2 : 2 ≤ W X := by
        dsimp only [W]
        calc
          (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log (Real.log (X : ℝ)) := Real.log_le_log (Real.exp_pos 2) hLX
      have hW_pos : 0 < W X := by linarith
      have hlogL₂ : Real.log (Real.log (L₂ X)) = (1 / 4 : ℝ) * W X := by
        dsimp only [L₂, W]
        rw [Real.log_exp, Real.log_rpow hu_pos (1 / 4 : ℝ)]
      have hlogL₁ : Real.log (Real.log (L₁ X)) = Real.log B + Real.log (W X) := by
        dsimp only [L₁, W]
        rw [Real.log_rpow hu_pos B, Real.log_mul hB_pos.ne' hW_pos.ne']
      rw [hlogL₂, hlogL₁]
      field_simp [hW_pos.ne']
      ring
    have hsum := (h2_zero.add h1_zero).add h3_lim
    rw [zero_add, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hloglog_top.eventually_ge_atTop 1] with X hWX
    have hW_ne : W X ≠ 0 := by linarith
    dsimp only [Function.comp_def]
    field_simp [hW_ne]
    ring
  have hpunc_zero :
      Tendsto (fun X : ℕ =>
          primeDilationThetaSum (primeIntervalBand (L₁ X) (L₂ X)) -
            primeDilationThetaSum (asymmetricPrimePool B X (T X)))
        atTop (𝓝 0) := by
    have hbound_zero : Tendsto (fun X : ℕ => 3 / Real.log (X : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [eventually_ge_atTop 6, hlog_top.eventually_ge_atTop (Real.exp 1), hT]
      with X hX6 hLX ⟨hTX1, hTX_ub⟩
    let Band := primeIntervalBand (L₁ X) (L₂ X)
    let Sdiv := Band.filter (fun p => p ∣ T X)
    have hdiff_eq :
        primeDilationThetaSum Band - primeDilationThetaSum (asymmetricPrimePool B X (T X)) =
          ∑ p ∈ Sdiv, primeDilationTheta p := by
      unfold primeDilationThetaSum asymmetricPrimePool
      have hsplit := Finset.sum_filter_add_sum_filter_not Band (fun p => p ∣ T X)
        primeDilationTheta
      dsimp only [Band, Sdiv] at hsplit ⊢
      linarith
    have hnn : 0 ≤ ∑ p ∈ Sdiv, primeDilationTheta p := by
      refine Finset.sum_nonneg fun p hp => ?_
      have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      unfold primeDilationTheta
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
      exact div_nonneg (sub_nonneg.mpr hp1) (sq_nonneg _)
    have hexp1_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hu_gt1 : 1 < Real.log (X : ℝ) := lt_of_lt_of_le hexp1_gt1 hLX
    have hL₁_ge_sq : (Real.log (X : ℝ)) ^ 2 ≤ L₁ X := by
      dsimp only [L₁]
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le hu_gt1.le (by norm_num; exact hB)
    have hL₁_ge_e : Real.exp 1 ≤ L₁ X := by
      have h1 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      exact hLX.trans (h1.trans hL₁_ge_sq)
    have hprod_dvd : (∏ p ∈ Sdiv, p) ∣ T X :=
      prod_primes_dvd_of_forall_dvd
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
    have hprod_le_TX : (∏ p ∈ Sdiv, p) ≤ T X := Nat.le_of_dvd hTX1 hprod_dvd
    have hpow_le : (L₁ X) ^ Sdiv.card ≤ (X : ℝ) ^ 3 := by
      have h1 : (L₁ X) ^ Sdiv.card ≤ ∏ p ∈ Sdiv, (p : ℝ) := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.le
      have h2 : (∏ p ∈ Sdiv, (p : ℝ)) ≤ (T X : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast hprod_le_TX
      have h3 : (T X : ℝ) ≤ 6 * (X : ℝ) ^ 2 := by exact_mod_cast hTX_ub
      have h4 : 6 * (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 3 := by
        have hXr : (6 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX6
        nlinarith
      exact h1.trans (h2.trans (h3.trans h4))
    have hcard_le : (Sdiv.card : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      have hL₁_pos : 0 < L₁ X := lt_of_lt_of_le (Real.exp_pos 1) hL₁_ge_e
      have hlog_L₁_ge1 : 1 ≤ Real.log (L₁ X) := by
        calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (L₁ X) := Real.log_le_log (Real.exp_pos 1) hL₁_ge_e
      have hlog_pow := Real.log_le_log (pow_pos hL₁_pos Sdiv.card) hpow_le
      rw [Real.log_pow, Real.log_pow] at hlog_pow
      have hmul_ge : (Sdiv.card : ℝ) ≤ (Sdiv.card : ℝ) * Real.log (L₁ X) := by
        simpa using mul_le_mul_of_nonneg_left hlog_L₁_ge1 (Nat.cast_nonneg Sdiv.card)
      have h3cast : ((3 : ℕ) : ℝ) * Real.log (X : ℝ) = 3 * Real.log (X : ℝ) := by norm_num
      linarith
    have hsum_le : (∑ p ∈ Sdiv, primeDilationTheta p) ≤ 3 / Real.log (X : ℝ) := by
      have hterm_le : ∀ p ∈ Sdiv, primeDilationTheta p ≤ 1 / (Real.log (X : ℝ)) ^ 2 := by
        intro p hp
        have hp_gt : L₁ X < (p : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
        have hp_pos : 0 < (p : ℝ) := lt_trans (lt_of_lt_of_le (Real.exp_pos 1) hL₁_ge_e) hp_gt
        have hθ_le : primeDilationTheta p ≤ 1 / (p : ℝ) := by
          unfold primeDilationTheta
          calc
            ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ (p : ℝ) / (p : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
            _ = 1 / (p : ℝ) := by
                rw [sq, div_mul_eq_div_div, div_self hp_pos.ne']
        have hinv_le : 1 / (p : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos (lt_trans zero_lt_one hu_gt1))
            (hL₁_ge_sq.trans hp_gt.le)
        exact hθ_le.trans hinv_le
      calc
        (∑ p ∈ Sdiv, primeDilationTheta p)
          ≤ ∑ _p ∈ Sdiv, 1 / (Real.log (X : ℝ)) ^ 2 := Finset.sum_le_sum hterm_le
        _ = (Sdiv.card : ℝ) * (1 / (Real.log (X : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * Real.log (X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 3 / Real.log (X : ℝ) := by
            have hu_ne : Real.log (X : ℝ) ≠ 0 := (lt_trans zero_lt_one hu_gt1).ne'
            rw [sq, mul_one_div, mul_div_mul_right 3 (Real.log (X : ℝ)) hu_ne]
    dsimp only [Band] at hdiff_eq
    rw [hdiff_eq, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hsum_le
  have hratio :
      Tendsto
        (fun X : ℕ => primeDilationThetaSum (asymmetricPrimePool B X (T X)) / W X)
        atTop (𝓝 (1 / 4 : ℝ)) := by
    have hp_div := hpunc_zero.div_atTop hloglog_top
    have hsub := hratio_unpunc.sub hp_div
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X _
    dsimp only [Function.comp_def]
    rw [← sub_div]
    ring_nf
  refine ⟨hratio, tendsto_atTop.mpr fun M => ?_⟩
  filter_upwards [hratio.eventually (eventually_gt_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)),
    hloglog_top.eventually_ge_atTop (max 1 (8 * M))] with X hrat hW
  have hW_pos : 0 < W X := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (8 * M)).trans hW)
  have hW_8M : 8 * M ≤ W X := (le_max_right 1 (8 * M)).trans hW
  have hmul : (1 / 8 : ℝ) * W X < primeDilationThetaSum (asymmetricPrimePool B X (T X)) :=
    (lt_div_iff₀ hW_pos).mp hrat
  linarith

/-! ## §4. Four-Factor Hyperbola Progression Bound for the Amplifier Diagonal -/

/-- **Balanced Product Multiplicity vs Four-Factor Divisor Multiplicity (`d_X(v)^2 ≤ τ(v)^2 ≤ τ_4(v)`):**
for every `X : ℕ` and `v ≥ 1`, `d_X(v)^2 ≤ (v.divisors.card)^2` and `(v.divisors.card)^2 ≤ τ_4(v)`
via the explicit GCD/LCM injection `(d₁, d₂) ↦ ((g, d₁ / g), (d₂ / g, v / lcm(d₁, d₂)))`. -/
theorem balancedProductCount_sq_le_tauFour (X : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    (balancedProductCount X v) ^ 2 ≤ v.divisors.card ^ 2 ∧
      v.divisors.card ^ 2 ≤ tauFour v := by
  have hv0 : v ≠ 0 := by omega
  have h1 : balancedProductCount X v ≤ v.divisors.card := by
    unfold balancedProductCount
    refine Finset.card_le_card_of_injOn (fun mn : ℕ × ℕ => mn.1) ?_ ?_
    · intro mn hmn
      have hmul : mn.1 * mn.2 = v := (Finset.mem_filter.mp hmn).2
      exact Nat.mem_divisors.mpr ⟨⟨mn.2, hmul.symm⟩, hv0⟩
    · intro mn₁ h₁ mn₂ h₂ heq
      have hmul₁ : mn₁.1 * mn₁.2 = v := (Finset.mem_filter.mp h₁).2
      have hmul₂ : mn₂.1 * mn₂.2 = v := (Finset.mem_filter.mp h₂).2
      have hm1_pos : 0 < mn₁.1 := by
        by_contra h0
        have hz : mn₁.1 = 0 := by omega
        rw [hz, zero_mul] at hmul₁
        omega
      rw [← heq, ← hmul₁] at hmul₂
      exact Prod.ext heq (Nat.mul_left_cancel hm1_pos hmul₂.symm)
  refine ⟨Nat.pow_le_pow_left h1 2, ?_⟩
  rw [sq, ← Finset.card_product]
  unfold tauFour
  let Φ : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun p =>
    ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2),
      (p.2 / Nat.gcd p.1 p.2, v / Nat.lcm p.1 p.2))
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hd1 : p.1 ∣ v := (Nat.mem_divisors.mp hp1).1
    have hd2 : p.2 ∣ v := (Nat.mem_divisors.mp hp2).1
    have hd1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd1 hv
    let g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hd1_pos
    have hg1 : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hg2 : g * (p.2 / g) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hlcm_eq : Nat.lcm p.1 p.2 = g * (p.1 / g) * (p.2 / g) := by
      have hgl : g * Nat.lcm p.1 p.2 = g * (g * (p.1 / g) * (p.2 / g)) := by
        calc
          g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
          _ = (g * (p.1 / g)) * (g * (p.2 / g)) := by conv_lhs => rw [← hg1, ← hg2]
          _ = g * (g * (p.1 / g) * (p.2 / g)) := by ring
      exact Nat.mul_left_cancel hg_pos hgl
    have hlcm_dvd : Nat.lcm p.1 p.2 ∣ v := Nat.lcm_dvd hd1 hd2
    have hprod : g * (p.1 / g) * (p.2 / g) * (v / Nat.lcm p.1 p.2) = v := by
      rw [← hlcm_eq]
      exact Nat.mul_div_cancel' hlcm_dvd
    have hm1 : g ∈ v.divisors :=
      Nat.mem_divisors.mpr ⟨⟨(p.1 / g) * (p.2 / g) * (v / Nat.lcm p.1 p.2), by
        rw [← hprod]; ring⟩, hv0⟩
    have hm2 : p.1 / g ∈ v.divisors :=
      Nat.mem_divisors.mpr ⟨⟨g * (p.2 / g) * (v / Nat.lcm p.1 p.2), by
        rw [← hprod]; ring⟩, hv0⟩
    have hm3 : p.2 / g ∈ v.divisors :=
      Nat.mem_divisors.mpr ⟨⟨g * (p.1 / g) * (v / Nat.lcm p.1 p.2), by
        rw [← hprod]; ring⟩, hv0⟩
    have hm4 : v / Nat.lcm p.1 p.2 ∈ v.divisors :=
      Nat.mem_divisors.mpr ⟨⟨g * (p.1 / g) * (p.2 / g), by
        rw [← hprod]; ring⟩, hv0⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩,
        Finset.mem_product.mpr ⟨hm3, hm4⟩⟩, hprod⟩
  · intro p₁ _ p₂ _ heq
    dsimp only [Φ] at heq
    rcases Prod.ext_iff.mp heq with ⟨h12, h34⟩
    rcases Prod.ext_iff.mp h12 with ⟨hg_eq, hq1_eq⟩
    rcases Prod.ext_iff.mp h34 with ⟨hq2_eq, _⟩
    have hp1_eq : p₁.1 = p₂.1 := by
      calc
        p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
        _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := by rw [hg_eq, hq1_eq]
        _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
    have hp2_eq : p₁.2 = p₂.2 := by
      calc
        p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
        _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := by rw [hg_eq, hq2_eq]
        _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
    exact Prod.ext hp1_eq hp2_eq

/-- **Four-Factor Hyperbola Progression Bound (`∑_{n ≤ N, n ≡ T (mod p)} τ_4(n)`):**
for every `N ≥ 1`, `T : ℕ`, and prime `p` with `¬(p ∣ T)`, the congruence-restricted sum of `τ_4(n)`
is bounded by `4 (N / p) (1 + log N)^3 + 4 N^(3 / 4) (1 + log N)^3`. -/
theorem sum_tauFour_mod_prime_le
    {N : ℕ} (hN : 1 ≤ N) (T : ℕ) {p : ℕ} (hp : p.Prime) (hpT : ¬ p ∣ T) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => (n : ZMod p) = (T : ZMod p)), (tauFour n : ℝ)) ≤
      4 * ((N : ℝ) / (p : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 +
        4 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  let I : Finset ℕ := Finset.Icc 1 N
  let S : Finset ℕ := I.filter (fun n => (n : ZMod p) = (T : ZMod p))
  let π : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun q => q.1.1 * q.1.2 * q.2.1 * q.2.2
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
      (fun q => π q ≤ N ∧ ((π q : ℕ) : ZMod p) = (T : ZMod p))
  have hsum_eq_Q : (∑ n ∈ S, tauFour n) = Q.card := by
    have hfiber : ∀ n ∈ S,
        tauFour n = (Q.filter (fun q => π q = n)).card := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnz⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
      have hn0 : n ≠ 0 := by omega
      unfold tauFour
      congr 1
      ext q
      simp only [Q, π, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩, ⟨⟨hd3, _⟩, ⟨hd4, _⟩⟩⟩, hprod⟩
        refine ⟨⟨⟨⟨⟨Nat.pos_of_dvd_of_pos hd1 hn1, (Nat.le_of_dvd hn1 hd1).trans hnN⟩,
          ⟨Nat.pos_of_dvd_of_pos hd2 hn1, (Nat.le_of_dvd hn1 hd2).trans hnN⟩⟩,
          ⟨⟨Nat.pos_of_dvd_of_pos hd3 hn1, (Nat.le_of_dvd hn1 hd3).trans hnN⟩,
          ⟨Nat.pos_of_dvd_of_pos hd4 hn1, (Nat.le_of_dvd hn1 hd4).trans hnN⟩⟩⟩,
          by rw [hprod]; exact ⟨hnN, hnz⟩⟩, hprod⟩
      · rintro ⟨⟨_, _⟩, hprod⟩
        refine ⟨⟨⟨⟨⟨⟨q.1.2 * q.2.1 * q.2.2, by rw [← hprod]; ring⟩, hn0⟩,
          ⟨⟨q.1.1 * q.2.1 * q.2.2, by rw [← hprod]; ring⟩, hn0⟩⟩,
          ⟨⟨⟨q.1.1 * q.1.2 * q.2.2, by rw [← hprod]; ring⟩, hn0⟩,
          ⟨⟨q.1.1 * q.1.2 * q.2.1, by rw [← hprod]; ring⟩, hn0⟩⟩⟩, hprod⟩
    have hmaps : ∀ q ∈ Q, π q ∈ S := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hleN, hmod⟩
      rcases Finset.mem_product.mp hqI with ⟨hq12, hq34⟩
      rcases Finset.mem_product.mp hq12 with ⟨hq1, hq2⟩
      rcases Finset.mem_product.mp hq34 with ⟨hq3, hq4⟩
      have h1 : 1 ≤ π q :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp hq1).1
          (Finset.mem_Icc.mp hq2).1) (Finset.mem_Icc.mp hq3).1) (Finset.mem_Icc.mp hq4).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hleN⟩, hmod⟩
    calc
      (∑ n ∈ S, tauFour n)
        = ∑ n ∈ S, (Q.filter (fun q => π q = n)).card := Finset.sum_congr rfl hfiber
      _ = ∑ n ∈ S, ∑ q ∈ Q, if π q = n then 1 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ q ∈ Q, ∑ n ∈ S, if π q = n then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ Q, 1 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.sum_ite_eq' S (π q) (fun _ => 1), if_pos (hmaps q hq)]
      _ = Q.card := (Finset.card_eq_sum_ones Q).symm
  let Qmax : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    Q.filter (fun q => q.1.1 ≤ q.2.2 ∧ q.1.2 ≤ q.2.2 ∧ q.2.1 ≤ q.2.2)
  have hQ_le_4 : Q.card ≤ 4 * Qmax.card := by
    let σ₁ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun q => ((q.2.2, q.1.2), (q.2.1, q.1.1))
    let σ₂ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun q => ((q.1.1, q.2.2), (q.2.1, q.1.2))
    let σ₃ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun q => ((q.1.1, q.1.2), (q.2.2, q.2.1))
    have hsub : Q ⊆ ((Qmax.image σ₁ ∪ Qmax.image σ₂) ∪ Qmax.image σ₃) ∪ Qmax := by
      intro q hq
      rcases q with ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩
      rcases Finset.mem_filter.mp hq with ⟨hqI, hleN, hmod⟩
      rcases Finset.mem_product.mp hqI with ⟨hq12, hq34⟩
      rcases Finset.mem_product.mp hq12 with ⟨hx₁, hx₂⟩
      rcases Finset.mem_product.mp hq34 with ⟨hx₃, hx₄⟩
      let m := max (max x₁ x₂) (max x₃ x₄)
      have hm1 : x₁ ≤ m := le_trans (le_max_left x₁ x₂) (le_max_left _ _)
      have hm2 : x₂ ≤ m := le_trans (le_max_right x₁ x₂) (le_max_left _ _)
      have hm3 : x₃ ≤ m := le_trans (le_max_left x₃ x₄) (le_max_right _ _)
      have hm4 : x₄ ≤ m := le_trans (le_max_right x₃ x₄) (le_max_right _ _)
      rcases max_choice (max x₁ x₂) (max x₃ x₄) with hmL | hmR
      · rcases max_choice x₁ x₂ with h1 | h2
        · have hm_eq : m = x₁ := hmL.trans h1
          rw [hm_eq] at hm1 hm2 hm3 hm4
          have hmem : ((x₄, x₂), (x₃, x₁)) ∈ Qmax := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hx₄, hx₂⟩, Finset.mem_product.mpr ⟨hx₃, hx₁⟩⟩, ?_, ?_⟩,
              hm4, hm2, hm3⟩
            · dsimp only [π] at hleN ⊢; linarith [show x₄ * x₂ * x₃ * x₁ = x₁ * x₂ * x₃ * x₄ by ring]
            · dsimp only [π] at hmod ⊢
              rwa [show x₄ * x₂ * x₃ * x₁ = x₁ * x₂ * x₃ * x₄ by ring]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨((x₄, x₂), (x₃, x₁)), hmem, rfl⟩)))
        · have hm_eq : m = x₂ := hmL.trans h2
          rw [hm_eq] at hm1 hm2 hm3 hm4
          have hmem : ((x₁, x₄), (x₃, x₂)) ∈ Qmax := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hx₁, hx₄⟩, Finset.mem_product.mpr ⟨hx₃, hx₂⟩⟩, ?_, ?_⟩,
              hm1, hm4, hm3⟩
            · dsimp only [π] at hleN ⊢; linarith [show x₁ * x₄ * x₃ * x₂ = x₁ * x₂ * x₃ * x₄ by ring]
            · dsimp only [π] at hmod ⊢
              rwa [show x₁ * x₄ * x₃ * x₂ = x₁ * x₂ * x₃ * x₄ by ring]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((x₁, x₄), (x₃, x₂)), hmem, rfl⟩)))
      · rcases max_choice x₃ x₄ with h3 | h4
        · have hm_eq : m = x₃ := hmR.trans h3
          rw [hm_eq] at hm1 hm2 hm3 hm4
          have hmem : ((x₁, x₂), (x₄, x₃)) ∈ Qmax := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hx₁, hx₂⟩, Finset.mem_product.mpr ⟨hx₄, hx₃⟩⟩, ?_, ?_⟩,
              hm1, hm2, hm4⟩
            · dsimp only [π] at hleN ⊢; linarith [show x₁ * x₂ * x₄ * x₃ = x₁ * x₂ * x₃ * x₄ by ring]
            · dsimp only [π] at hmod ⊢
              rwa [show x₁ * x₂ * x₄ * x₃ = x₁ * x₂ * x₃ * x₄ by ring]
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((x₁, x₂), (x₄, x₃)), hmem, rfl⟩))
        · have hm_eq : m = x₄ := hmR.trans h4
          rw [hm_eq] at hm1 hm2 hm3 hm4
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hm1, hm2, hm3⟩)
    calc
      Q.card ≤ (((Qmax.image σ₁ ∪ Qmax.image σ₂) ∪ Qmax.image σ₃) ∪ Qmax).card :=
        Finset.card_le_card hsub
      _ ≤ ((Qmax.image σ₁ ∪ Qmax.image σ₂) ∪ Qmax.image σ₃).card + Qmax.card :=
        Finset.card_union_le _ _
      _ ≤ (Qmax.image σ₁ ∪ Qmax.image σ₂).card + (Qmax.image σ₃).card + Qmax.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (Qmax.image σ₁).card + (Qmax.image σ₂).card + (Qmax.image σ₃).card + Qmax.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ Qmax.card + Qmax.card + Qmax.card + Qmax.card :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Finset.card_image_le)
          (Finset.card_image_le)) (Finset.card_image_le)) _
      _ = 4 * Qmax.card := by omega
  let T₃ : Finset ((ℕ × ℕ) × ℕ) :=
    ((I ×ˢ I) ×ˢ I).filter
      (fun t => ((t.1.1 * t.1.2 * t.2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) ∧
        ¬ p ∣ (t.1.1 * t.1.2 * t.2))
  have hQmax_fiber :
      Qmax.card ≤
        ∑ t ∈ T₃,
          ((I.filter (fun d => d ≤ N / (t.1.1 * t.1.2 * t.2) ∧
            (((t.1.1 * t.1.2 * t.2) * d : ℕ) : ZMod p) = (T : ZMod p))).card) := by
    have hproj : ∀ q ∈ Qmax, ((q.1.1, q.1.2), q.2.1) ∈ T₃ ∧
        q.2.2 ∈ I.filter (fun d => d ≤ N / (q.1.1 * q.1.2 * q.2.1) ∧
          (((q.1.1 * q.1.2 * q.2.1) * d : ℕ) : ZMod p) = (T : ZMod p)) := by
      intro q hq
      rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      rcases Finset.mem_filter.mp hq with ⟨hqQ, had, hbd, hcd⟩
      rcases Finset.mem_filter.mp hqQ with ⟨hqI, hleN, hmod⟩
      rcases Finset.mem_product.mp hqI with ⟨hab, hcdI⟩
      rcases Finset.mem_product.mp hab with ⟨haI, hbI⟩
      rcases Finset.mem_product.mp hcdI with ⟨hcI, hdI⟩
      dsimp only [π] at hleN hmod
      have hu_pos : 0 < a * b * c :=
        Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp haI).1 (Finset.mem_Icc.mp hbI).1)
          (Finset.mem_Icc.mp hcI).1
      have habc_le_d3 : a * b * c ≤ d * d * d :=
        Nat.mul_le_mul (Nat.mul_le_mul had hbd) hcd
      have hpow4 : (a * b * c) ^ 4 ≤ N ^ 3 := by
        calc
          (a * b * c) ^ 4 = (a * b * c) ^ 3 * (a * b * c) := by ring
          _ ≤ (a * b * c) ^ 3 * (d * d * d) := Nat.mul_le_mul_left _ habc_le_d3
          _ = (a * b * c * d) ^ 3 := by ring
          _ ≤ N ^ 3 := Nat.pow_le_pow_left hleN 3
      have hrpow_le : ((a * b * c : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        have hcast : ((a * b * c : ℕ) : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) ^ (3 : ℕ) := by
          exact_mod_cast hpow4
        have hr := Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast ((a * b * c : ℕ) : ℝ) 4,
          ← Real.rpow_mul (Nat.cast_nonneg _),
          show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast (N : ℝ) 3,
          ← Real.rpow_mul (Nat.cast_nonneg _),
          show (3 : ℝ) * (1 / 4 : ℝ) = 3 / 4 by norm_num] at hr
        exact hr
      have hnp : ¬ p ∣ (a * b * c) := by
        intro hp_abc
        have hz0 : ((a * b * c : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (a * b * c) p).mpr hp_abc
        rw [Nat.cast_mul, hz0, zero_mul] at hmod
        exact hpT ((ZMod.natCast_eq_zero_iff T p).mp hmod.symm)
      have hd_div : d ≤ N / (a * b * c) :=
        (Nat.le_div_iff_mul_le hu_pos).mpr (by linarith [show d * (a * b * c) = a * b * c * d by ring])
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hab, hcI⟩, hrpow_le, hnp⟩,
        Finset.mem_filter.mpr ⟨hdI, hd_div, hmod⟩⟩
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ⟨((q.1.1, q.1.2), q.2.1), q.2.2⟩) ?_ ?_
    · intro q hq
      rcases hproj q hq with ⟨ht, hd⟩
      exact Finset.mem_sigma.mpr ⟨ht, hd⟩
    · intro q₁ _ q₂ _ heq
      rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      rfl
  have hQmax_real :
      (Qmax.card : ℝ) ≤
        ((N : ℝ) / (p : ℝ)) *
            (∑ t ∈ T₃, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) +
          (T₃.card : ℝ) := by
    have hstep1 : (Qmax.card : ℝ) ≤
        ∑ t ∈ T₃,
          (((I.filter (fun d => d ≤ N / (t.1.1 * t.1.2 * t.2) ∧
            (((t.1.1 * t.1.2 * t.2) * d : ℕ) : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ) := by
      exact_mod_cast hQmax_fiber
    have hrow : ∀ t ∈ T₃,
        (((I.filter (fun d => d ≤ N / (t.1.1 * t.1.2 * t.2) ∧
          (((t.1.1 * t.1.2 * t.2) * d : ℕ) : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ) ≤
          ((N : ℝ) / (p : ℝ)) * (1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) + 1 := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htI, _, hnp⟩
      rcases Finset.mem_product.mp htI with ⟨hab, hcI⟩
      rcases Finset.mem_product.mp hab with ⟨haI, hbI⟩
      let u : ℕ := t.1.1 * t.1.2 * t.2
      have hu_pos : 1 ≤ u :=
        Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp haI).1 (Finset.mem_Icc.mp hbI).1)
          (Finset.mem_Icc.mp hcI).1
      have hcop : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      obtain ⟨v, hv_eq⟩ := (ZMod.isUnit_iff_coprime u p).mpr hcop
      let z₀ : ZMod p := (↑v⁻¹ : ZMod p) * (T : ZMod p)
      have hsub_d :
          I.filter (fun d => d ≤ N / u ∧ ((u * d : ℕ) : ZMod p) = (T : ZMod p)) ⊆
            (Finset.Ioc 0 (0 + N / u)).filter (fun d => (d : ZMod p) = z₀) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdI, hd_le, hmod⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
        rw [Nat.cast_mul, ← hv_eq] at hmod
        have hdz : (d : ZMod p) = z₀ := by
          dsimp only [z₀]
          rw [← hmod, ← mul_assoc, Units.inv_mul, one_mul]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hdz⟩
      have hcard_le :
          (((I.filter (fun d => d ≤ N / u ∧ ((u * d : ℕ) : ZMod p) = (T : ZMod p))).card : ℕ) : ℝ) ≤
            ((((Finset.Ioc 0 (0 + N / u)).filter (fun d => (d : ZMod p) = z₀)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_d
      have hz_approx := abs_card_Ioc_zmod_eq_sub_le 0 (N / u) hp.one_le z₀
      have hdiv_le : ((N / u : ℕ) : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
        have hf := (_root_.RHTower.natDiv_frac_mem (N := N) hu_pos).1
        linarith
      have hcast_u : (u : ℝ) = (t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ) := by
        dsimp only [u]
        push_cast
        ring
      have h1 :
          ((((Finset.Ioc 0 (0 + N / u)).filter (fun d => (d : ZMod p) = z₀)).card : ℕ) : ℝ) ≤
            ((N / u : ℕ) : ℝ) / (p : ℝ) + 1 := by
        linarith [(abs_le.mp hz_approx).2]
      have h2 : ((N / u : ℕ) : ℝ) / (p : ℝ) ≤ ((N : ℝ) / (u : ℝ)) / (p : ℝ) :=
        div_le_div_of_nonneg_right hdiv_le (Nat.cast_nonneg p)
      have h3 : ((N : ℝ) / (u : ℝ)) / (p : ℝ) =
          ((N : ℝ) / (p : ℝ)) * (1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) := by
        rw [hcast_u]
        ring
      exact hcard_le.trans (h1.trans (by linarith [h2, h3]))
    calc
      (Qmax.card : ℝ)
        ≤ ∑ t ∈ T₃,
            (((N : ℝ) / (p : ℝ)) * (1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) + 1) :=
          hstep1.trans (Finset.sum_le_sum hrow)
      _ = ((N : ℝ) / (p : ℝ)) *
            (∑ t ∈ T₃, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) +
          (T₃.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hharm : (∑ k ∈ I, 1 / (k : ℝ)) ≤ 1 + Real.log (N : ℝ) :=
    _root_.RHTower.Sieve.sum_Icc_one_div_le_one_add_log N
  have hharm_nn : 0 ≤ ∑ k ∈ I, 1 / (k : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hlog_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by
    have h0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hsum_T₃_inv :
      (∑ t ∈ T₃, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) ≤
        (1 + Real.log (N : ℝ)) ^ 3 := by
    have hsub_sum :
        (∑ t ∈ T₃, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) ≤
          ∑ t ∈ (I ×ˢ I) ×ˢ I, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hprod_eq :
        (∑ t ∈ (I ×ˢ I) ×ˢ I, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) =
          (∑ k ∈ I, 1 / (k : ℝ)) ^ 3 := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      have hinner : ∀ a ∈ I, ∀ b ∈ I,
          (∑ c ∈ I, 1 / ((a : ℝ) * (b : ℝ) * (c : ℝ))) =
            (1 / (a : ℝ)) * (1 / (b : ℝ)) * (∑ c ∈ I, 1 / (c : ℝ)) := by
        intro a _ b _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      calc
        (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, 1 / ((a : ℝ) * (b : ℝ) * (c : ℝ)))
          = ∑ a ∈ I, ∑ b ∈ I, (1 / (a : ℝ)) * (1 / (b : ℝ)) * (∑ c ∈ I, 1 / (c : ℝ)) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hinner a ha b hb
        _ = (∑ a ∈ I, 1 / (a : ℝ)) * (∑ b ∈ I, 1 / (b : ℝ)) * (∑ c ∈ I, 1 / (c : ℝ)) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            rw [← Finset.sum_mul, ← mul_assoc]
        _ = (∑ k ∈ I, 1 / (k : ℝ)) ^ 3 := by ring
    exact hsub_sum.trans (hprod_eq ▸ pow_le_pow_left₀ hharm_nn hharm 3)
  have hcard_T₃ :
      (T₃.card : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
    have hsplit_T₃ :
        T₃.card ≤
          ∑ ab ∈ I ×ˢ I,
            (Finset.Icc 1 ⌊(N : ℝ) ^ (3 / 4 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))⌋₊).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun t : (ℕ × ℕ) × ℕ => ⟨t.1, t.2⟩) ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htI, hrpow, _⟩
        rcases Finset.mem_product.mp htI with ⟨hab, hcI⟩
        rcases Finset.mem_product.mp hab with ⟨haI, hbI⟩
        have hc1 : 1 ≤ t.2 := (Finset.mem_Icc.mp hcI).1
        have hab_pos : 0 < (t.1.1 : ℝ) * (t.1.2 : ℝ) := by
          have ha1 : 0 < (t.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp haI).1
          have hb1 : 0 < (t.1.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hbI).1
          exact mul_pos ha1 hb1
        have hc_le : (t.2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) / ((t.1.1 : ℝ) * (t.1.2 : ℝ)) := by
          rw [le_div_iff₀ hab_pos, mul_comm]
          simpa [Nat.cast_mul] using hrpow
        exact Finset.mem_sigma.mpr ⟨hab, Finset.mem_Icc.mpr ⟨hc1, Nat.le_floor hc_le⟩⟩
      · intro t₁ _ t₂ _ heq
        rcases t₁ with ⟨ab₁, c₁⟩
        rcases t₂ with ⟨ab₂, c₂⟩
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
    have hstep1 : (T₃.card : ℝ) ≤
        ∑ ab ∈ I ×ˢ I,
          ((Finset.Icc 1 ⌊(N : ℝ) ^ (3 / 4 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))⌋₊).card : ℝ) := by
      exact_mod_cast hsplit_T₃
    have hstep2 :
        (∑ ab ∈ I ×ˢ I,
          ((Finset.Icc 1 ⌊(N : ℝ) ^ (3 / 4 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))⌋₊).card : ℝ)) ≤
          (N : ℝ) ^ (3 / 4 : ℝ) * (∑ k ∈ I, 1 / (k : ℝ)) ^ 2 := by
      have hterm : ∀ ab ∈ I ×ˢ I,
          ((Finset.Icc 1 ⌊(N : ℝ) ^ (3 / 4 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))⌋₊).card : ℝ) ≤
            (N : ℝ) ^ (3 / 4 : ℝ) * ((1 / (ab.1 : ℝ)) * (1 / (ab.2 : ℝ))) := by
        intro ab _
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        calc
          (⌊(N : ℝ) ^ (3 / 4 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))⌋₊ : ℝ)
            ≤ (N : ℝ) ^ (3 / 4 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) :=
              Nat.floor_le (by positivity)
          _ = (N : ℝ) ^ (3 / 4 : ℝ) * ((1 / (ab.1 : ℝ)) * (1 / (ab.2 : ℝ))) := by ring
      calc
        (∑ ab ∈ I ×ˢ I,
            ((Finset.Icc 1 ⌊(N : ℝ) ^ (3 / 4 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))⌋₊).card : ℝ))
          ≤ ∑ ab ∈ I ×ˢ I, (N : ℝ) ^ (3 / 4 : ℝ) * ((1 / (ab.1 : ℝ)) * (1 / (ab.2 : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (N : ℝ) ^ (3 / 4 : ℝ) * ∑ ab ∈ I ×ˢ I, (1 / (ab.1 : ℝ)) * (1 / (ab.2 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = (N : ℝ) ^ (3 / 4 : ℝ) * (∑ k ∈ I, 1 / (k : ℝ)) ^ 2 := by
            congr 1
            rw [Finset.sum_product, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
    have hpow2_le_3 : (∑ k ∈ I, 1 / (k : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 3 := by
      calc
        (∑ k ∈ I, 1 / (k : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hharm_nn hharm 2
        _ = (1 + Real.log (N : ℝ)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (1 + Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (sq_nonneg _)
        _ = (1 + Real.log (N : ℝ)) ^ 3 := by ring
    exact hstep1.trans (hstep2.trans
      (mul_le_mul_of_nonneg_left hpow2_le_3 (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
  have hsum_real : (∑ n ∈ S, (tauFour n : ℝ)) = (Q.card : ℝ) := by
    rw [← Nat.cast_sum, hsum_eq_Q]
  have hQ_real : (Q.card : ℝ) ≤ 4 * (Qmax.card : ℝ) := by exact_mod_cast hQ_le_4
  have hNp_nn : 0 ≤ (N : ℝ) / (p : ℝ) := by positivity
  calc
    (∑ n ∈ S, (tauFour n : ℝ)) = (Q.card : ℝ) := hsum_real
    _ ≤ 4 * (Qmax.card : ℝ) := hQ_real
    _ ≤ 4 * (((N : ℝ) / (p : ℝ)) *
          (∑ t ∈ T₃, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) + (T₃.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hQmax_real (by norm_num)
    _ ≤ 4 * (((N : ℝ) / (p : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 +
          (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) := by
        gcongr
    _ = 4 * ((N : ℝ) / (p : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 +
          4 * (N : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by ring

end
end GaloisForLFunctions.Goldbach.Dilation

#print axioms GaloisForLFunctions.Goldbach.Dilation.moebius_primeDilation_amplifier_eq
#print axioms GaloisForLFunctions.Goldbach.Dilation.sq_moebius_primeDilation_residual_le
#print axioms GaloisForLFunctions.Goldbach.Dilation.abs_productWeighted_turanKubilius_variance_sub_le
#print axioms GaloisForLFunctions.Goldbach.Dilation.tendsto_dualSubpowerBand_thetaSum
#print axioms GaloisForLFunctions.Goldbach.Dilation.tendsto_asymmetricPool_thetaSum_atTop
#print axioms GaloisForLFunctions.Goldbach.Dilation.balancedProductCount_sq_le_tauFour
#print axioms GaloisForLFunctions.Goldbach.Dilation.sum_tauFour_mod_prime_le
