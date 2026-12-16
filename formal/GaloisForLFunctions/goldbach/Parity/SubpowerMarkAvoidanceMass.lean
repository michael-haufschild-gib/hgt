import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingCharacterPrimes
import GaloisForLFunctions.ShortIntervalPrimesInProgressions.PrimesInShortProgressions
import GaloisForLFunctions.RHTower.MertensSecondRealVariable

/-!
# Subpower Auxiliary-Mark Avoidance Mass, Power-Saving Prime Progressions, and Support-Floor Barrier

For a subpower prime band `0 < α < β < 1` and integer target `T ≥ 2` (`L = log T`), let
`𝒫_T(α, β) = {ℓ prime : exp(L^α) < ℓ ≤ exp(L^β), ℓ ∤ T}` be the punctured subpower prime pool,
`Z_T(α, β) = {1 ≤ p < T : p prime, ∀ ℓ ∈ 𝒫_T(α, β), ℓ ∤ (T - p)}` be the mark-avoidance prime
locus, `δ_{α, β}(T) = ∏_{ℓ ∈ 𝒫_T(α, β)} (1 - 1 / (ℓ - 1))` be the reduced Euler avoidance density,
and `V_{α, β}(T) = ∑_{p ∈ Z_T(α, β)} log p` be the missed prime mass.

This module establishes unconditionally:

1. **Exact orthogonal support-floor decomposition and optimal uniform reciprocal mark**
   (`mark_avoidance_orthogonal_l2_decomposition`, `mark_avoidance_l2_lower_bound`,
   `mark_avoidance_l1_lower_bound`, `uniformReciprocalMark_eq_indicator`,
   `uniformReciprocalMark_attains_l2_minimum`): every complex function vanishing on `Z` has
   weighted `L²` and `L¹` distance to `1` bounded below by `∑_{x ∈ Z} w(x)`, and the linear
   pool-prime divisor mark `∑_{ℓ ∈ 𝒫, ℓ ∣ n} 1 / ω_𝒫(n)` attains `V_{α, β}(T)` simultaneously
   in `L²(log p)` and `L¹(log p)`.
2. **Unconditional modulus-uniform power-saving prime-in-progression estimate**
   (`exists_abs_primeLog_progression_sub_le_power_saving`): via the Stage-2 zero-free half-plane
   `Re ρ ≤ 139987 / 160000`, there exist `T₀` and `C > 0` such that for all `T ≥ T₀` and all
   `1 ≤ d ≤ T^(1 / 4)` with `gcd(T, d) = 1`,
   `|∑_{1 ≤ p < T, p prime, d ∣ (T - p)} log p - T / φ(d)| ≤ C * T^(49 / 50) * (log T)^3`.
3. **Unconditional subpower band-avoidance prime asymptotic and Goldbach-scale norm barrier**
   (`tendsto_puncturedEulerDensity_mul_rpow_log`, `tendsto_markAvoidancePrimeMass_div`,
   `eventually_markAvoidance_l2_exceeds_goldbach_scale`): for every `0 < α < β < 1`,
   `δ_{α, β}(T) * (log T)^(β - α) → 1` and `V_{α, β}(T) / (T * (log T)^(α - β)) → 1` as `T → ∞`.
   In particular, because `β - α < 1`, every `𝒫_T(α, β)`-supported divisor mark incurs `L²(log p)`
   approximation error strictly exceeding `K * T / log T` for every `K > 0`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset Complex Filter ArithmeticFunction
open GaloisForLFunctions.Goldbach.MajorArcs
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.ShortIntervalPrimesInProgressions
open scoped BigOperators Classical Topology

noncomputable section
set_option autoImplicit false

/-! ## §1. Subpower Prime Pool, Mark-Avoidance Locus, and Orthogonal Support-Floor Law -/

/-- Unpunctured subpower prime band `{ℓ prime : exp((log T)^α) < ℓ ≤ exp((log T)^β)}`. -/
def unpuncturedSubpowerBand (α β : ℝ) (T : ℕ) : Finset ℕ :=
  (Icc 2 ⌊Real.exp (Real.log (T : ℝ) ^ β)⌋₊).filter
    (fun ℓ : ℕ => ℓ.Prime ∧ Real.exp (Real.log (T : ℝ) ^ α) < (ℓ : ℝ))

/-- Punctured subpower prime pool `{ℓ prime : exp((log T)^α) < ℓ ≤ exp((log T)^β), ℓ ∤ T}`. -/
def subpowerPrimePool (α β : ℝ) (T : ℕ) : Finset ℕ :=
  (unpuncturedSubpowerBand α β T).filter (fun ℓ : ℕ => ¬ ℓ ∣ T)

/-- Primes `1 ≤ p < T` whose shifted complement `T - p` avoids all primes in `subpowerPrimePool`. -/
def markAvoidancePrimes (α β : ℝ) (T : ℕ) : Finset ℕ :=
  ((Ico 1 T).filter Nat.Prime).filter
    (fun p : ℕ => ∀ ℓ ∈ subpowerPrimePool α β T, ¬ ℓ ∣ T - p)

/-- Log-weighted prime mass `V_{α, β}(T) = ∑_{p ∈ Z_T(α, β)} log p` missed by all pool marks. -/
def markAvoidancePrimeMass (α β : ℝ) (T : ℕ) : ℝ :=
  ∑ p ∈ markAvoidancePrimes α β T, Real.log (p : ℝ)

/-- Reduced Euler avoidance density `δ_{α, β}(T) = ∏_{ℓ ∈ 𝒫_T(α, β)} (1 - 1 / (ℓ - 1))`. -/
def puncturedEulerDensity (α β : ℝ) (T : ℕ) : ℝ :=
  ∏ ℓ ∈ subpowerPrimePool α β T, (1 - 1 / ((ℓ : ℝ) - 1))

/-- Number of primes in `P` dividing `n`. -/
def poolPrimeCount (P : Finset ℕ) (n : ℕ) : ℕ :=
  (P.filter (fun ℓ : ℕ => ℓ ∣ n)).card

/-- Uniform reciprocal divisor mark `∑_{ℓ ∈ P, ℓ ∣ n} 1 / ω_P(n)`. -/
def uniformReciprocalMark (P : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ _ℓ ∈ P.filter (fun ℓ : ℕ => ℓ ∣ n), (1 : ℂ) / (poolPrimeCount P n : ℂ)

/-- **Exact orthogonal support-floor `L²` decomposition:** for any finite set `S`, real weight `w`,
zero-locus predicate `P_zero`, and `f : ι → ℂ` vanishing on `S.filter P_zero`,
`∑_{x ∈ S} w(x) ‖1 - f(x)‖² = ∑_{x ∈ S, P_zero x} w(x) + ∑_{x ∈ S, ¬ P_zero x} w(x) ‖1 - f(x)‖²`. -/
theorem mark_avoidance_orthogonal_l2_decomposition {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (P_zero : ι → Prop) (f : ι → ℂ) (hf : ∀ x ∈ S.filter P_zero, f x = 0) :
    ∑ x ∈ S, w x * ‖1 - f x‖ ^ 2 =
      (∑ x ∈ S.filter P_zero, w x) +
        ∑ x ∈ S.filter (fun x => ¬ P_zero x), w x * ‖1 - f x‖ ^ 2 := by
  rw [← sum_filter_add_sum_filter_not S P_zero (fun x => w x * ‖1 - f x‖ ^ 2)]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [hf x hx, sub_zero, norm_one, one_pow, mul_one]

/-- **Sharp `L²` support-floor lower bound** for any function vanishing on `S.filter P_zero`. -/
theorem mark_avoidance_l2_lower_bound {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (P_zero : ι → Prop) (f : ι → ℂ)
    (hf : ∀ x ∈ S.filter P_zero, f x = 0) :
    ∑ x ∈ S.filter P_zero, w x ≤ ∑ x ∈ S, w x * ‖1 - f x‖ ^ 2 := by
  rw [mark_avoidance_orthogonal_l2_decomposition S w P_zero f hf]
  refine le_add_of_nonneg_right (sum_nonneg fun x hx => ?_)
  exact mul_nonneg (hw x (mem_filter.mp hx).1) (sq_nonneg _)

/-- **Sharp `L¹` support-floor lower bound** for any function vanishing on `S.filter P_zero`. -/
theorem mark_avoidance_l1_lower_bound {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (P_zero : ι → Prop) (f : ι → ℂ)
    (hf : ∀ x ∈ S.filter P_zero, f x = 0) :
    ∑ x ∈ S.filter P_zero, w x ≤ ∑ x ∈ S, w x * ‖1 - f x‖ := by
  rw [← sum_filter_add_sum_filter_not S P_zero (fun x => w x * ‖1 - f x‖)]
  have h1 : ∑ x ∈ S.filter P_zero, w x * ‖1 - f x‖ = ∑ x ∈ S.filter P_zero, w x := by
    refine sum_congr rfl fun x hx => ?_
    rw [hf x hx, sub_zero, norm_one, mul_one]
  rw [h1]
  refine le_add_of_nonneg_right (sum_nonneg fun x hx => ?_)
  exact mul_nonneg (hw x (mem_filter.mp hx).1) (norm_nonneg _)

/-- `uniformReciprocalMark P n` vanishes when `n` avoids all primes in `P` and equals `1` otherwise. -/
theorem uniformReciprocalMark_eq_indicator (P : Finset ℕ) (n : ℕ) :
    uniformReciprocalMark P n = if ∀ ℓ ∈ P, ¬ ℓ ∣ n then 0 else 1 := by
  unfold uniformReciprocalMark poolPrimeCount
  by_cases hall : ∀ ℓ ∈ P, ¬ ℓ ∣ n
  · rw [if_pos hall]
    have hemp : P.filter (fun ℓ : ℕ => ℓ ∣ n) = ∅ := by
      rw [filter_eq_empty_iff]
      exact hall
    simp [hemp]
  · rw [if_neg hall, sum_const, nsmul_eq_mul]
    have hne : (P.filter (fun ℓ : ℕ => ℓ ∣ n)).card ≠ 0 := by
      intro hc
      rw [card_eq_zero, filter_eq_empty_iff] at hc
      exact hall hc
    have hneC : ((P.filter (fun ℓ : ℕ => ℓ ∣ n)).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact mul_one_div_cancel hneC

/-- `uniformReciprocalMark` attains the exact support-floor minimum `markAvoidancePrimeMass α β T`
simultaneously in `L²(log p)` and `L¹(log p)`. -/
theorem uniformReciprocalMark_attains_l2_minimum (α β : ℝ) (T : ℕ) :
    (∑ p ∈ (Ico 1 T).filter Nat.Prime,
        Real.log (p : ℝ) * ‖1 - uniformReciprocalMark (subpowerPrimePool α β T) (T - p)‖ ^ 2 =
      markAvoidancePrimeMass α β T) ∧
    (∑ p ∈ (Ico 1 T).filter Nat.Prime,
        Real.log (p : ℝ) * ‖1 - uniformReciprocalMark (subpowerPrimePool α β T) (T - p)‖ =
      markAvoidancePrimeMass α β T) := by
  let P_zero : ℕ → Prop := fun p => ∀ ℓ ∈ subpowerPrimePool α β T, ¬ ℓ ∣ T - p
  have hf_zero : ∀ p ∈ ((Ico 1 T).filter Nat.Prime).filter P_zero,
      uniformReciprocalMark (subpowerPrimePool α β T) (T - p) = 0 := by
    intro p hp
    rw [uniformReciprocalMark_eq_indicator, if_pos (mem_filter.mp hp).2]
  have hf_one : ∀ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => ¬ P_zero p),
      uniformReciprocalMark (subpowerPrimePool α β T) (T - p) = 1 := by
    intro p hp
    rw [uniformReciprocalMark_eq_indicator, if_neg (mem_filter.mp hp).2]
  constructor
  · rw [mark_avoidance_orthogonal_l2_decomposition _ _ P_zero
      (fun p => uniformReciprocalMark (subpowerPrimePool α β T) (T - p)) hf_zero]
    have hoff : ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => ¬ P_zero p),
        Real.log (p : ℝ) * ‖1 - uniformReciprocalMark (subpowerPrimePool α β T) (T - p)‖ ^ 2 = 0 := by
      refine sum_eq_zero fun p hp => ?_
      rw [hf_one p hp, sub_self, norm_zero, sq, mul_zero, mul_zero]
    rw [hoff, add_zero]
    rfl
  · rw [← sum_filter_add_sum_filter_not ((Ico 1 T).filter Nat.Prime) P_zero]
    have hon : ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter P_zero,
        Real.log (p : ℝ) * ‖1 - uniformReciprocalMark (subpowerPrimePool α β T) (T - p)‖ =
        markAvoidancePrimeMass α β T := by
      refine sum_congr rfl fun p hp => ?_
      rw [hf_zero p hp, sub_zero, norm_one, mul_one]
    have hoff : ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => ¬ P_zero p),
        Real.log (p : ℝ) * ‖1 - uniformReciprocalMark (subpowerPrimePool α β T) (T - p)‖ = 0 := by
      refine sum_eq_zero fun p hp => ?_
      rw [hf_one p hp, sub_self, norm_zero, mul_zero]
    rw [hon, hoff, add_zero]

/-! ## §2. Unconditional Modulus-Uniform Power-Saving Prime-in-Progression Theorem -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have hsq : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
    have he := Real.exp_one_lt_d9
    norm_num at he ⊢
    linarith only [he]
  nlinarith only [hsq, Real.exp_pos (1 / 2)]

private lemma chebyshevTheta_sub_eq_sum_Ioc {N Q : ℕ} (hNQ : N ≤ Q) :
    Chebyshev.theta (Q : ℝ) - Chebyshev.theta (N : ℝ) =
      ∑ p ∈ (Ioc N Q).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsplit : (Ioc 0 Q).filter Nat.Prime =
      (Ioc 0 N).filter Nat.Prime ∪ (Ioc N Q).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_union, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hQ⟩, hp⟩
      by_cases hpN : p ≤ N
      · exact Or.inl ⟨⟨h0, hpN⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hQ⟩, hp⟩
    · rintro (⟨⟨h0, hN⟩, hp⟩ | ⟨⟨hN, hQ⟩, hp⟩)
      · exact ⟨⟨h0, hN.trans hNQ⟩, hp⟩
      · exact ⟨⟨by omega, hQ⟩, hp⟩
  have hdisj : Disjoint ((Ioc 0 N).filter Nat.Prime) ((Ioc N Q).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p h1 h2
    have hp1 := (mem_Ioc.mp (mem_filter.mp h1).1).2
    have hp2 := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left]

private lemma abs_dyadic_primeLog_progression_sub_le
    {N₀ N Q T d : ℕ}
    (htw : ∀ N' : ℕ, N₀ ≤ N' → ∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M),
      ψ ≠ 1 → ψ.IsPrimitive → ∀ t : ℕ, N' ≤ t → t ≤ 2 * N' →
        ‖∑ n ∈ Ioc N' t, twistedVM ψ n‖ ≤ (7 + Real.log M) * (N' : ℝ) ^ (49 / 50 : ℝ))
    (hNN0 : N₀ ≤ N) (hNbig : 4294967296 ≤ N) (hd1 : 1 ≤ d) (hdN : d < N)
    (hNQ : N ≤ Q) (hQ2 : Q ≤ 2 * N) (hQT : Q ≤ T)
    (a : ZMod d) (ha : IsUnit a) :
    |(∑ p ∈ (Ioc N Q).filter Nat.Prime,
        if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
      ((Q : ℝ) - (N : ℝ)) / (d.totient : ℝ)| ≤
      (1604 * (RHTower.xiLineTwoLogDerivConstant + 2) + 10) *
        (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
  haveI : NeZero d := ⟨by omega⟩
  have hTbig : (4294967296 : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (hNbig.trans (hNQ.trans hQT))
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by linarith only [hTbig]
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hTbig]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hNT_r : (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hNQ.trans hQT)
  have hQT_r : (Q : ℝ) ≤ (T : ℝ) := by exact_mod_cast hQT
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have he := Real.exp_one_lt_d9
    linarith only [he, hTbig]
  have hφ_pos : (0 : ℝ) < (d.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hd1)
  have hφ_ge1 : (1 : ℝ) ≤ (d.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hd1)
  set S := (Ioc N Q).filter Nat.Prime
  have hpt_res : ∀ p ∈ S,
      (if (p : ZMod d) = a then Real.log (p : ℝ) else 0) =
        ArithmeticFunction.vonMangoldt.residueClass a p := by
    intro p hpS
    have hp : p.Prime := (mem_filter.mp hpS).2
    unfold ArithmeticFunction.vonMangoldt.residueClass
    by_cases hpa : (p : ZMod d) = a <;>
      simp [Set.indicator_apply, hpa, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hchar_expand :
      ((∑ p ∈ S, if (p : ZMod d) = a then Real.log (p : ℝ) else 0 : ℝ) : ℂ) =
        (d.totient : ℂ)⁻¹ *
          (((Chebyshev.theta (Q : ℝ) - Chebyshev.theta (N : ℝ) : ℝ) : ℂ) +
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
              χ a⁻¹ * ∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)) := by
    rw [sum_congr rfl hpt_res, Complex.ofReal_sum]
    have hexp : ∀ p ∈ S,
        ((ArithmeticFunction.vonMangoldt.residueClass a p : ℝ) : ℂ) =
          (d.totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ d,
              χ a⁻¹ * (χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)) :=
      fun p _ => ArithmeticFunction.vonMangoldt.residueClass_apply ha p
    rw [sum_congr rfl hexp, ← mul_sum, sum_comm]
    congr 1
    simp_rw [← mul_sum]
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ d))]
    congr 1
    have hainv : IsUnit (a⁻¹ : ZMod d) :=
      isUnit_iff_exists_inv.mpr ⟨a, ZMod.inv_mul_of_unit a ha⟩
    rw [MulChar.one_apply hainv, one_mul, chebyshevTheta_sub_eq_sum_Ioc hNQ, Complex.ofReal_sum]
    refine sum_congr rfl fun p hpS => ?_
    rcases mem_filter.mp hpS with ⟨hpI, hp⟩
    have hdp : d < p := lt_trans hdN (mem_Ioc.mp hpI).1
    have hcop : Nat.Coprime p d :=
      hp.coprime_iff_not_dvd.mpr fun hdvd => absurd (Nat.le_of_dvd hd1 hdvd) (by omega)
    have hup : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hcop
    rw [MulChar.one_apply hup, one_mul, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hdiff_c :
      (((∑ p ∈ S, if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
          ((Q : ℝ) - (N : ℝ)) / (d.totient : ℝ) : ℝ) : ℂ) =
        (d.totient : ℂ)⁻¹ *
          ((((Chebyshev.theta (Q : ℝ) - Chebyshev.theta (N : ℝ)) -
              ((Q : ℝ) - (N : ℝ)) : ℝ) : ℂ) +
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
              χ a⁻¹ * ∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, hchar_expand, Complex.ofReal_div, Complex.ofReal_natCast,
      mul_add, div_eq_inv_mul]
    push_cast
    ring
  have habs_le :
      |(∑ p ∈ S, if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
          ((Q : ℝ) - (N : ℝ)) / (d.totient : ℝ)| ≤
        |(Chebyshev.theta (Q : ℝ) - Chebyshev.theta (N : ℝ)) - ((Q : ℝ) - (N : ℝ))| /
            (d.totient : ℝ) +
          (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
              ‖∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c, norm_mul, norm_inv,
      Complex.norm_natCast]
    have htri := (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hφ_pos.le)
    rw [mul_add, ← div_eq_inv_mul] at hmul
    refine hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_)
      (inv_nonneg.mpr hφ_pos.le)))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ a⁻¹)
  -- Bound the principal `θ` term
  have hθ_bound :
      |(Chebyshev.theta (Q : ℝ) - Chebyshev.theta (N : ℝ)) - ((Q : ℝ) - (N : ℝ))| /
          (d.totient : ℝ) ≤
        1604 * (RHTower.xiLineTwoLogDerivConstant + 2) *
          (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
    have hdiv_le :
        |(Chebyshev.theta (Q : ℝ) - Chebyshev.theta (N : ℝ)) - ((Q : ℝ) - (N : ℝ))| /
            (d.totient : ℝ) ≤
          |(Chebyshev.theta (Q : ℝ) - (Q : ℝ)) - (Chebyshev.theta (N : ℝ) - (N : ℝ))| := by
      rw [show (Chebyshev.theta (Q : ℝ) - Chebyshev.theta (N : ℝ)) - ((Q : ℝ) - (N : ℝ)) =
        (Chebyshev.theta (Q : ℝ) - (Q : ℝ)) - (Chebyshev.theta (N : ℝ) - (N : ℝ)) by ring]
      exact div_le_self (abs_nonneg _) hφ_ge1
    have hQ_th := abs_chebyshevTheta_sub_le_stage2 (x := (Q : ℝ))
      (by exact_mod_cast (hNbig.trans hNQ))
    have hN_th := abs_chebyshevTheta_sub_le_stage2 (x := (N : ℝ))
      (by exact_mod_cast hNbig)
    have hA_nn : 0 ≤ RHTower.xiLineTwoLogDerivConstant + 2 := by
      have := RHTower.xiLineTwoLogDerivConstant_nonneg; linarith
    have hQ_exp : (Q : ℝ) ^ stage2Exponent * Real.log (Q : ℝ) ^ 2 ≤
        (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
      have h1 : (Q : ℝ) ^ stage2Exponent ≤ (T : ℝ) ^ (49 / 50 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hQ1 (by unfold stage2Exponent; norm_num)).trans
          (Real.rpow_le_rpow (by positivity) hQT_r (by norm_num))
      have h2 : Real.log (Q : ℝ) ^ 2 ≤ Real.log (T : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hQ1) (Real.log_le_log (by positivity) hQT_r) 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hTpos.le _)
    have hN_exp : (N : ℝ) ^ stage2Exponent * Real.log (N : ℝ) ^ 2 ≤
        (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ^ stage2Exponent ≤ (T : ℝ) ^ (49 / 50 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hN1 (by unfold stage2Exponent; norm_num)).trans
          (Real.rpow_le_rpow (by positivity) hNT_r (by norm_num))
      have h2 : Real.log (N : ℝ) ^ 2 ≤ Real.log (T : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hN1) (Real.log_le_log (by positivity) hNT_r) 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hTpos.le _)
    have htri := (abs_sub (Chebyshev.theta (Q : ℝ) - (Q : ℝ))
      (Chebyshev.theta (N : ℝ) - (N : ℝ)))
    nlinarith only [hdiv_le, htri, hQ_th, hN_th, hQ_exp, hN_exp, hA_nn]
  -- Bound each nonprincipal character twist
  have hχ_each : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
      ‖∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)‖ ≤
        10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := ne_of_mem_erase hχ
    haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hψ1 : χ.primitiveCharacter ≠ 1 := primitiveCharacter_ne_one hχ1
    have hψprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hcond_le_T : (χ.conductor : ℝ) ≤ (T : ℝ) := by
      have hnat : χ.conductor ≤ T :=
        (Nat.le_of_dvd hd1 χ.conductor_dvd_level).trans (hdN.le.trans (hNQ.trans hQT))
      exact_mod_cast hnat
    have hlog_cond : Real.log (χ.conductor : ℝ) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero χ.conductor_ne_zero)) hcond_le_T
    have hdecomp :
        ∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) =
          ∑ n ∈ Ioc N Q, twistedVM χ.primitiveCharacter n -
            ∑ n ∈ (Ioc N Q).filter (fun n => ¬ n.Prime), twistedVM χ.primitiveCharacter n := by
      rw [← sum_filter_add_sum_filter_not (Ioc N Q) Nat.Prime
        (fun n => twistedVM χ.primitiveCharacter n)]
      have hpr_eq :
          ∑ p ∈ S, twistedVM χ.primitiveCharacter p =
            ∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) := by
        refine sum_congr rfl fun p hpS => ?_
        rcases mem_filter.mp hpS with ⟨hpI, hp⟩
        have hdp : d < p := lt_trans hdN (mem_Ioc.mp hpI).1
        unfold twistedVM
        rw [primitiveCharacter_apply_prime χ hp hd1 hdp]
      rw [hpr_eq, add_sub_cancel_right]
    have h1_tw := htw N hNN0 χ.conductor χ.primitiveCharacter hψ1 hψprim Q hNQ hQ2
    have h1_T :
        ‖∑ n ∈ Ioc N Q, twistedVM χ.primitiveCharacter n‖ ≤
          8 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
      have h7 : 7 + Real.log (χ.conductor : ℝ) ≤ 8 * Real.log (T : ℝ) ^ 2 := by
        nlinarith only [hlog_cond, hlogT_ge1]
      have hNrpow : (N : ℝ) ^ (49 / 50 : ℝ) ≤ (T : ℝ) ^ (49 / 50 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hNT_r (by norm_num)
      calc
        ‖∑ n ∈ Ioc N Q, twistedVM χ.primitiveCharacter n‖
          ≤ (8 * Real.log (T : ℝ) ^ 2) * (T : ℝ) ^ (49 / 50 : ℝ) :=
            h1_tw.trans (mul_le_mul h7 hNrpow (Real.rpow_nonneg (Nat.cast_nonneg N) _)
              (by positivity))
        _ = 8 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by ring
    have h2_pp :
        ‖∑ n ∈ (Ioc N Q).filter (fun n => ¬ n.Prime), twistedVM χ.primitiveCharacter n‖ ≤
          2 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
      calc
        ‖∑ n ∈ (Ioc N Q).filter (fun n => ¬ n.Prime), twistedVM χ.primitiveCharacter n‖
          ≤ ∑ n ∈ (Ioc N Q).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
            (norm_sum_le _ _).trans (sum_le_sum fun n _ => norm_twistedVM_le n)
        _ ≤ Chebyshev.psi (Q : ℝ) - Chebyshev.theta (Q : ℝ) := by
            have hfl := sum_window_not_prime_le (x := (N : ℝ)) (y := (Q : ℝ)) (Nat.cast_nonneg N)
            simpa only [Nat.floor_natCast] using hfl
        _ ≤ 2 * Real.sqrt (Q : ℝ) * Real.log (Q : ℝ) := Chebyshev.psi_sub_theta_le hQ1
        _ ≤ 2 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
            have hsq_le : Real.sqrt (Q : ℝ) ≤ (T : ℝ) ^ (49 / 50 : ℝ) := by
              rw [Real.sqrt_eq_rpow]
              exact (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)).trans
                (Real.rpow_le_rpow (by positivity) hQT_r (by norm_num))
            have hlog_le : Real.log (Q : ℝ) ≤ Real.log (T : ℝ) ^ 2 := by
              have hlQ : Real.log (Q : ℝ) ≤ Real.log (T : ℝ) :=
                Real.log_le_log (by positivity) hQT_r
              nlinarith only [hlQ, hlogT_ge1]
            have hm := mul_le_mul hsq_le hlog_le (Real.log_nonneg hQ1)
              (Real.rpow_nonneg hTpos.le (49 / 50 : ℝ))
            linarith only [hm]
    rw [hdecomp]
    have htri := norm_sub_le
      (∑ n ∈ Ioc N Q, twistedVM χ.primitiveCharacter n)
      (∑ n ∈ (Ioc N Q).filter (fun n => ¬ n.Prime), twistedVM χ.primitiveCharacter n)
    linarith only [htri, h1_T, h2_pp]
  have hχ_avg :
      (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
            ‖∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)‖ ≤
        10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
    have hsum_le :
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
            ‖∑ p ∈ S, χ p * ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ)‖ ≤
          (d.totient : ℝ) * (10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) := by
      calc
        _ ≤ ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
              (10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) := sum_le_sum hχ_each
        _ ≤ ∑ _χ : DirichletCharacter ℂ d,
              (10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
        _ = (d.totient : ℝ) * (10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) := by
            rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
    calc
      (d.totient : ℝ)⁻¹ * _
        ≤ (d.totient : ℝ)⁻¹ *
            ((d.totient : ℝ) * (10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hφ_pos.le)
      _ = 10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 :=
          inv_mul_cancel_left₀ hφ_pos.ne' _
  calc
    |(∑ p ∈ S, if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
        ((Q : ℝ) - (N : ℝ)) / (d.totient : ℝ)|
      ≤ 1604 * (RHTower.xiLineTwoLogDerivConstant + 2) *
            (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 +
          10 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 :=
        habs_le.trans (add_le_add hθ_bound hχ_avg)
    _ = (1604 * (RHTower.xiLineTwoLogDerivConstant + 2) + 10) *
          (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by ring

/-- **Unconditional Modulus-Uniform Power-Saving Prime-in-Progression Theorem:**
there exist `T₀ ∈ ℕ` and `C > 0` such that for all `T ≥ T₀` and all `1 ≤ d ≤ T^(1 / 4)` with
`Nat.Coprime T d`,
`|∑_{1 ≤ p < T, p prime, d ∣ (T - p)} log p - T / φ(d)| ≤ C * T^(49 / 50) * (log T)^3`. -/
theorem exists_abs_primeLog_progression_sub_le_power_saving :
    ∃ T₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, T₀ ≤ T → ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) → Nat.Coprime T d →
      |(∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => d ∣ T - p), Real.log (p : ℝ)) -
          (T : ℝ) / (d.totient : ℝ)| ≤
        C * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by
  obtain ⟨N₀, htw⟩ := exists_norm_sum_twistedVM_le_power_saving
  let B₀ : ℕ := max N₀ 4294967296
  have hB0_pos : 1 ≤ B₀ := le_trans (by norm_num) (le_max_right N₀ 4294967296)
  have hev_T : ∀ᶠ T : ℕ in atTop,
      ((B₀ : ℝ) + 2) ≤ (T : ℝ) ^ (1 / 2 : ℝ) ∧
        (T : ℝ) ^ (1 / 4 : ℝ) < (T : ℝ) ^ (1 / 2 : ℝ) := by
    have ht1 : Tendsto (fun T : ℕ => (T : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht1.eventually_ge_atTop ((B₀ : ℝ) + 2), eventually_ge_atTop 16]
      with T h1 hT16
    refine ⟨h1, ?_⟩
    have hTr : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
    exact Real.rpow_lt_rpow_of_exponent_lt hTr (by norm_num)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev_T
  let E₀ : ℝ := 1604 * (RHTower.xiLineTwoLogDerivConstant + 2) + 10
  have hE₀_pos : 0 < E₀ := by
    have := RHTower.xiLineTwoLogDerivConstant_nonneg
    dsimp only [E₀]; linarith
  refine ⟨max T₁ 4294967296, 3 * E₀ + 4, by positivity,
    fun T hT d hd1 hd_ub hcopTd => ?_⟩
  rcases hT₁ T ((le_max_left _ _).trans hT) with ⟨hB0_sqrt, h14_12⟩
  have hT_big : 4294967296 ≤ T := (le_max_right _ _).trans hT
  have hTr_big : (4294967296 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_big
  have hTr1 : (1 : ℝ) ≤ (T : ℝ) := by linarith only [hTr_big]
  have hTr_pos : (0 : ℝ) < (T : ℝ) := by linarith only [hTr_big]
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have he := Real.exp_one_lt_d9
    linarith only [he, hTr_big]
  haveI : NeZero d := ⟨by omega⟩
  let a : ZMod d := (T : ZMod d)
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime T d).mpr hcopTd
  have hφ_ge1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd1)
  -- Equivalence `d ∣ T - p ↔ (p : ZMod d) = a` for `p < T`
  have hdvd_iff : ∀ p : ℕ, p < T → (d ∣ T - p ↔ (p : ZMod d) = a) := by
    intro p hpT
    have hadd : T - p + p = T := Nat.sub_add_cancel hpT.le
    constructor
    · intro hdvd
      have hz : ((T - p : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (T - p) d).mpr hdvd
      have hcast : (((T - p + p : ℕ) : ZMod d)) = (T : ZMod d) := congrArg Nat.cast hadd
      rw [Nat.cast_add, hz, zero_add] at hcast
      exact hcast
    · intro hmod
      apply (ZMod.natCast_eq_zero_iff (T - p) d).mp
      have hcast : (((T - p + p : ℕ) : ZMod d)) = (T : ZMod d) := congrArg Nat.cast hadd
      rw [Nat.cast_add, hmod] at hcast
      exact add_right_eq_self.mp hcast
  have hrew_full :
      ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => d ∣ T - p), Real.log (p : ℝ) =
        ∑ p ∈ (Ioc 0 (T - 1)).filter Nat.Prime,
          if (p : ZMod d) = a then Real.log (p : ℝ) else 0 := by
    rw [sum_filter]
    have hset : (Ico 1 T).filter Nat.Prime = (Ioc 0 (T - 1)).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_Ico, mem_Ioc]; omega
    rw [hset]
    refine sum_congr rfl fun p hp => ?_
    have hpT : p < T := by have := (mem_Ioc.mp (mem_filter.mp hp).1).2; omega
    by_cases hdvd : d ∣ T - p
    · rw [if_pos hdvd, if_pos ((hdvd_iff p hpT).mp hdvd)]
    · rw [if_neg hdvd, if_neg (fun h => hdvd ((hdvd_iff p hpT).mpr h))]
  rw [hrew_full]
  -- Choose base cutoff `M₀ = ⌊√T⌋₊ + 1`
  let M₀ : ℕ := ⌊(T : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1
  have hM0_gt_sqrt : (T : ℝ) ^ (1 / 2 : ℝ) < (M₀ : ℝ) := by
    dsimp only [M₀]; push_cast; exact Nat.lt_floor_add_one _
  have hM0_le_sqrt : (M₀ : ℝ) ≤ (T : ℝ) ^ (1 / 2 : ℝ) + 1 := by
    dsimp only [M₀]; push_cast
    linarith only [Nat.floor_le (Real.rpow_nonneg hTr_pos.le (1 / 2 : ℝ))]
  have hB0_le_M0 : B₀ ≤ M₀ := by
    have hr : (B₀ : ℝ) < (M₀ : ℝ) := by linarith only [hB0_sqrt, hM0_gt_sqrt]
    exact (Nat.lt_of_cast_lt hr).le
  have hd_lt_M0 : d < M₀ := by
    have hr : (d : ℝ) < (M₀ : ℝ) := lt_trans (lt_of_le_of_lt hd_ub h14_12) hM0_gt_sqrt
    exact Nat.lt_of_cast_lt hr
  have hM0_le_T1 : M₀ ≤ T - 1 := by
    have h2sqrt : (T : ℝ) ^ (1 / 2 : ℝ) + 2 ≤ (T : ℝ) := by
      have hhalf : (T : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (T : ℝ) := by
        have h1 : (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) = (T : ℝ) := by
          rw [← Real.rpow_add hTr_pos]; norm_num
        have h2 : (4 : ℝ) ≤ (T : ℝ) ^ (1 / 2 : ℝ) := by
          calc
            (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (T : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by linarith only [hTr_big]) (by norm_num)
        nlinarith only [h1, h2]
      linarith only [hhalf, hTr_big]
    have hr : (M₀ : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
      linarith only [hM0_le_sqrt, h2sqrt]
    exact_mod_cast hr
  -- Define cumulative discrepancy `D(t)`
  let D : ℕ → ℝ := fun t =>
    (∑ p ∈ (Ioc 0 t).filter Nat.Prime,
      if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
    (t : ℝ) / (d.totient : ℝ)
  have hD_step : ∀ {N Q : ℕ}, M₀ ≤ N → N ≤ Q → Q ≤ 2 * N → Q ≤ T - 1 →
      |D Q - D N| ≤ E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
    intro N Q hMN hNQ hQ2 hQT1
    have hsplit : (Ioc 0 Q).filter Nat.Prime =
        (Ioc 0 N).filter Nat.Prime ∪ (Ioc N Q).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_union, mem_Ioc]
      constructor
      · rintro ⟨⟨h0, hQ⟩, hp⟩
        by_cases hpN : p ≤ N
        · exact Or.inl ⟨⟨h0, hpN⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hQ⟩, hp⟩
      · rintro (⟨⟨h0, hN⟩, hp⟩ | ⟨⟨hN, hQ⟩, hp⟩)
        · exact ⟨⟨h0, hN.trans hNQ⟩, hp⟩
        · exact ⟨⟨by omega, hQ⟩, hp⟩
    have hdisj : Disjoint ((Ioc 0 N).filter Nat.Prime) ((Ioc N Q).filter Nat.Prime) := by
      rw [disjoint_left]
      intro p h1 h2
      have hp1 := (mem_Ioc.mp (mem_filter.mp h1).1).2
      have hp2 := (mem_Ioc.mp (mem_filter.mp h2).1).1
      omega
    have hdiff_eq : D Q - D N =
        (∑ p ∈ (Ioc N Q).filter Nat.Prime,
          if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
        ((Q : ℝ) - (N : ℝ)) / (d.totient : ℝ) := by
      dsimp only [D]
      rw [hsplit, sum_union hdisj]
      ring
    rw [hdiff_eq]
    exact abs_dyadic_primeLog_progression_sub_le htw
      ((le_max_left N₀ 4294967296).trans (hB0_le_M0.trans hMN))
      ((le_max_right N₀ 4294967296).trans (hB0_le_M0.trans hMN))
      hd1 (lt_of_lt_of_le hd_lt_M0 hMN) hNQ hQ2 (hQT1.trans (Nat.sub_le T 1)) a ha
  -- Dyadic telescoping `t_j = min (T - 1) (2^j * M₀)`
  let tseq : ℕ → ℕ := fun j => min (T - 1) (2 ^ j * M₀)
  have ht_ind : ∀ k : ℕ,
      |D (tseq k) - D M₀| ≤ (k : ℝ) * (E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) := by
    intro k
    induction k with
    | zero =>
        have ht0 : tseq 0 = M₀ := by dsimp only [tseq]; rw [pow_zero, one_mul, min_eq_right hM0_le_T1]
        rw [ht0, sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ j ih =>
        have hstep_j : |D (tseq (j + 1)) - D (tseq j)| ≤
            E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 := by
          by_cases hcap : T - 1 ≤ 2 ^ j * M₀
          · have heq1 : tseq j = T - 1 := min_eq_left hcap
            have heq2 : tseq (j + 1) = T - 1 :=
              min_eq_left (hcap.trans (by rw [pow_succ']; exact Nat.le_mul_of_pos_left _ two_pos))
            rw [heq1, heq2, sub_self, abs_zero]
            positivity
          · rw [not_le] at hcap
            have hj_eq : tseq j = 2 ^ j * M₀ := min_eq_right hcap.le
            have hMN : M₀ ≤ tseq j := by
              rw [hj_eq]; exact Nat.le_mul_of_pos_left M₀ (pow_pos two_pos j)
            have hNQ : tseq j ≤ tseq (j + 1) := by
              dsimp only [tseq]
              exact min_le_min_left (T - 1)
                (by rw [pow_succ', mul_assoc]; exact Nat.le_mul_of_pos_left _ two_pos)
            have hQ2 : tseq (j + 1) ≤ 2 * tseq j := by
              rw [hj_eq]
              dsimp only [tseq]
              rw [pow_succ', mul_assoc]
              exact min_le_right _ _
            exact hD_step hMN hNQ hQ2 (min_le_left _ _)
        calc
          |D (tseq (j + 1)) - D M₀|
            = |(D (tseq (j + 1)) - D (tseq j)) + (D (tseq j) - D M₀)| := by ring_nf
          _ ≤ |D (tseq (j + 1)) - D (tseq j)| + |D (tseq j) - D M₀| := abs_add_le _ _
          _ ≤ E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2 +
                (j : ℝ) * (E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) :=
              add_le_add hstep_j ih
          _ = ((j + 1 : ℕ) : ℝ) * (E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) := by
              push_cast; ring
  let K_dyad : ℕ := ⌊3 * Real.log (T : ℝ)⌋₊
  have hK_le : (K_dyad : ℝ) ≤ 3 * Real.log (T : ℝ) :=
    Nat.floor_le (by positivity)
  have htK_eq : tseq K_dyad = T - 1 := by
    apply min_eq_left
    have hK_gt : 2 * Real.log (T : ℝ) < (K_dyad : ℝ) := by
      have hlt := Nat.lt_floor_add_one (3 * Real.log (T : ℝ))
      linarith only [hlt, hlogT_ge1]
    have hlog2 := half_lt_log_two
    have hexp_lt : (T : ℝ) < (2 : ℝ) ^ K_dyad := by
      rw [← Real.exp_log hTr_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
      apply Real.exp_lt_exp.mpr
      nlinarith only [hK_gt, hlog2, hlogT_ge1]
    have hT_lt_pow : T ≤ 2 ^ K_dyad := (Nat.lt_of_cast_lt hexp_lt).le
    have hM0_pos : 1 ≤ M₀ := hB0_pos.trans hB0_le_M0
    exact (Nat.sub_le T 1).trans (hT_lt_pow.trans (Nat.le_mul_of_pos_right _ hM0_pos))
  -- Initial block `|D M₀|` and endpoint `1 / φ(d)`
  have hDM0_le : |D M₀| ≤ 3 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by
    dsimp only [D]
    have hsum_low :
        ∑ p ∈ (Ioc 0 M₀).filter Nat.Prime,
            (if (p : ZMod d) = a then Real.log (p : ℝ) else 0) ≤
          (M₀ : ℝ) * Real.log (T : ℝ) := by
      have hterm_le : ∀ p ∈ (Ioc 0 M₀).filter Nat.Prime,
          (if (p : ZMod d) = a then Real.log (p : ℝ) else 0) ≤ Real.log (T : ℝ) := by
        intro p hp
        rcases mem_Ioc.mp (mem_filter.mp hp).1 with ⟨hp0, hpM0⟩
        split_ifs
        · exact Real.log_le_log (by exact_mod_cast hp0)
            (by exact_mod_cast (hpM0.trans (hM0_le_T1.trans (Nat.sub_le T 1))))
        · exact Real.log_nonneg hTr1
      calc
        _ ≤ ∑ _p ∈ (Ioc 0 M₀).filter Nat.Prime, Real.log (T : ℝ) := sum_le_sum hterm_le
        _ ≤ ∑ _p ∈ Ioc 0 M₀, Real.log (T : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Real.log_nonneg hTr1
        _ = (M₀ : ℝ) * Real.log (T : ℝ) := by
            rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    have hsum_nn :
        0 ≤ ∑ p ∈ (Ioc 0 M₀).filter Nat.Prime,
          (if (p : ZMod d) = a then Real.log (p : ℝ) else 0) := by
      refine sum_nonneg fun p hp => ?_
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
      · exact le_rfl
    have hdiv_low : 0 ≤ (M₀ : ℝ) / (d.totient : ℝ) ∧ (M₀ : ℝ) / (d.totient : ℝ) ≤ (M₀ : ℝ) :=
      ⟨by positivity, div_le_self (Nat.cast_nonneg M₀) hφ_ge1⟩
    have hM0_rpow : (M₀ : ℝ) ≤ 2 * (T : ℝ) ^ (49 / 50 : ℝ) := by
      have h1 : (T : ℝ) ^ (1 / 2 : ℝ) ≤ (T : ℝ) ^ (49 / 50 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hTr1 (by norm_num)
      have h2 : (1 : ℝ) ≤ (T : ℝ) ^ (49 / 50 : ℝ) := Real.one_le_rpow hTr1 (by norm_num)
      linarith only [hM0_le_sqrt, h1, h2]
    have habs_M0 :
        |(∑ p ∈ (Ioc 0 M₀).filter Nat.Prime,
            if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
          (M₀ : ℝ) / (d.totient : ℝ)| ≤
          (M₀ : ℝ) * Real.log (T : ℝ) := by
      rw [abs_le]
      have hM0_le_prod : (M₀ : ℝ) ≤ (M₀ : ℝ) * Real.log (T : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg M₀) hlogT_ge1
      constructor <;> linarith only [hsum_nn, hsum_low, hdiv_low.1, hdiv_low.2, hM0_le_prod]
    refine habs_M0.trans ?_
    have hlog_cube : Real.log (T : ℝ) ≤ Real.log (T : ℝ) ^ 3 := by
      have hsq : 1 ≤ Real.log (T : ℝ) ^ 2 := by nlinarith only [hlogT_ge1]
      calc
        Real.log (T : ℝ) = Real.log (T : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (T : ℝ) * Real.log (T : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by linarith only [hlogT_ge1])
        _ = Real.log (T : ℝ) ^ 3 := by ring
    calc
      (M₀ : ℝ) * Real.log (T : ℝ)
        ≤ (2 * (T : ℝ) ^ (49 / 50 : ℝ)) * Real.log (T : ℝ) ^ 3 :=
          mul_le_mul hM0_rpow hlog_cube (by linarith only [hlogT_ge1]) (by positivity)
      _ ≤ 3 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by
          have : 0 ≤ (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by positivity
          linarith only [this]
  have hend_diff :
      |(∑ p ∈ (Ioc 0 (T - 1)).filter Nat.Prime,
          if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
        (T : ℝ) / (d.totient : ℝ)| ≤
        |D (T - 1) - D M₀| + |D M₀| + 1 := by
    have hT1_cast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    have hsplit :
        (∑ p ∈ (Ioc 0 (T - 1)).filter Nat.Prime,
            if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
          (T : ℝ) / (d.totient : ℝ) =
        (D (T - 1) - D M₀) + D M₀ - 1 / (d.totient : ℝ) := by
      dsimp only [D]
      rw [hT1_cast]
      ring
    rw [hsplit]
    have h1 : |1 / (d.totient : ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (lt_of_lt_of_le zero_lt_one hφ_ge1)).mpr hφ_ge1
    have htri1 := abs_sub ((D (T - 1) - D M₀) + D M₀) (1 / (d.totient : ℝ))
    have htri2 := abs_add_le (D (T - 1) - D M₀) (D M₀)
    linarith only [htri1, htri2, h1]
  have h1_le_cube : (1 : ℝ) ≤ (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by
    have hr1 : (1 : ℝ) ≤ (T : ℝ) ^ (49 / 50 : ℝ) := Real.one_le_rpow hTr1 (by norm_num)
    have hl3 : (1 : ℝ) ≤ Real.log (T : ℝ) ^ 3 := by
      exact one_le_pow₀ hlogT_ge1
    nlinarith only [hr1, hl3]
  have hdyad_bound :
      |D (T - 1) - D M₀| ≤ 3 * E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by
    rw [← htK_eq]
    refine (ht_ind K_dyad).trans ?_
    calc
      (K_dyad : ℝ) * (E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2)
        ≤ (3 * Real.log (T : ℝ)) * (E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = 3 * E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by ring
  calc
    |(∑ p ∈ (Ioc 0 (T - 1)).filter Nat.Prime,
        if (p : ZMod d) = a then Real.log (p : ℝ) else 0) -
      (T : ℝ) / (d.totient : ℝ)|
      ≤ 3 * E₀ * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 +
          3 * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 +
          (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 :=
        hend_diff.trans (add_le_add (add_le_add hdyad_bound hDM0_le) h1_le_cube)
    _ = (3 * E₀ + 4) * (T : ℝ) ^ (49 / 50 : ℝ) * Real.log (T : ℝ) ^ 3 := by ring

/-! ## §3. Bonferroni Sieve, Symmetric Tail Bound, and Mertens Evaluation of `V_{α, β}(T)` -/

private lemma alternating_choose_sum {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) =
      (-1 : ℝ) ^ K * (Nat.choose (m - 1) K : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  simp only [Nat.add_sub_cancel]
  induction K with
  | zero => simp
  | succ j ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ n j, Nat.cast_add, pow_succ (-1 : ℝ) j]
      ring

private lemma bonferroni_finset_sandwich (P : Finset ℕ) (n r : ℕ) :
    (∑ J ∈ P.powerset.filter (fun J => J.card ≤ 2 * r + 1),
        (-1 : ℝ) ^ J.card * (if ∀ ℓ ∈ J, ℓ ∣ n then (1 : ℝ) else 0)) ≤
      (if ∀ ℓ ∈ P, ¬ ℓ ∣ n then (1 : ℝ) else 0) ∧
    (if ∀ ℓ ∈ P, ¬ ℓ ∣ n then (1 : ℝ) else 0) ≤
      (∑ J ∈ P.powerset.filter (fun J => J.card ≤ 2 * r),
        (-1 : ℝ) ^ J.card * (if ∀ ℓ ∈ J, ℓ ∣ n then (1 : ℝ) else 0)) := by
  let S := P.filter (fun ℓ => ℓ ∣ n)
  have hcollapse : ∀ K : ℕ,
      ∑ J ∈ P.powerset.filter (fun J => J.card ≤ K),
          (-1 : ℝ) ^ J.card * (if ∀ ℓ ∈ J, ℓ ∣ n then (1 : ℝ) else 0) =
        ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (Nat.choose S.card k : ℝ) := by
    intro K
    have hsub_eq :
        ∑ J ∈ P.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card * (if ∀ ℓ ∈ J, ℓ ∣ n then (1 : ℝ) else 0) =
          ∑ J ∈ S.powerset.filter (fun J => J.card ≤ K), (-1 : ℝ) ^ J.card := by
      rw [← sum_filter]
      have hset :
          (P.powerset.filter (fun J => J.card ≤ K)).filter (fun J => ∀ ℓ ∈ J, ℓ ∣ n) =
            S.powerset.filter (fun J => J.card ≤ K) := by
        ext J
        simp only [mem_filter, mem_powerset, S, subset_iff]
        constructor
        · rintro ⟨⟨hJP, hJK⟩, hdvd⟩
          exact ⟨fun ℓ hℓ => mem_filter.mpr ⟨hJP hℓ, hdvd ℓ hℓ⟩, hJK⟩
        · rintro ⟨hJS, hJK⟩
          exact ⟨⟨fun ℓ hℓ => (mem_filter.mp (hJS hℓ)).1, hJK⟩,
            fun ℓ hℓ => (mem_filter.mp (hJS hℓ)).2⟩
      rw [hset]
      exact sum_congr rfl fun _ _ => mul_one _
    rw [hsub_eq]
    have hbiU :
        S.powerset.filter (fun J => J.card ≤ K) =
          (range (K + 1)).biUnion (fun k => S.powersetCard k) := by
      ext J
      simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · rintro ⟨hJS, hJK⟩
        exact ⟨J.card, by omega, hJS, rfl⟩
      · rintro ⟨k, hk, hJS, rfl⟩
        exact ⟨hJS, by omega⟩
    have hdisj :
        (↑(range (K + 1)) : Set ℕ).PairwiseDisjoint (fun k => S.powersetCard k) := by
      intro k₁ _ k₂ _ hne
      rw [disjoint_left]
      intro J h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    rw [hbiU, sum_biUnion hdisj]
    refine sum_congr rfl fun k _ => ?_
    have hconst : ∀ J ∈ S.powersetCard k, (-1 : ℝ) ^ J.card = (-1 : ℝ) ^ k :=
      fun J hJ => by rw [(mem_powersetCard.mp hJ).2]
    rw [sum_congr rfl hconst, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  rw [hcollapse (2 * r + 1), hcollapse (2 * r)]
  by_cases hemp : S.card = 0
  · have hall : ∀ ℓ ∈ P, ¬ ℓ ∣ n := by
      have hs0 : S = ∅ := card_eq_zero.mp hemp
      rwa [filter_eq_empty_iff] at hs0
    rw [if_pos hall, hemp]
    have heval0 : ∀ K : ℕ,
        ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (Nat.choose 0 k : ℝ) = 1 := by
      intro K
      rw [sum_eq_single 0]
      · simp
      · intro k _ hk0
        rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨j, rfl⟩
        simp
      · intro hnot
        exact absurd (mem_range.mpr (Nat.succ_pos K)) hnot
    rw [heval0, heval0]
    exact ⟨le_rfl, le_rfl⟩
  · have hnot_all : ¬ (∀ ℓ ∈ P, ¬ ℓ ∣ n) := by
      intro hall
      apply hemp
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hall
    rw [if_neg hnot_all, alternating_choose_sum (Nat.pos_of_ne_zero hemp) (2 * r + 1),
      alternating_choose_sum (Nat.pos_of_ne_zero hemp) (2 * r)]
    have hodd : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have heven : (-1 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    rw [hodd, heven, one_mul, neg_one_mul]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

private lemma prime_set_prod_dvd_iff_and_totient {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) {J : Finset ℕ} (hJP : J ⊆ P) :
    (∀ n : ℕ, (∏ ℓ ∈ J, ℓ) ∣ n ↔ ∀ ℓ ∈ J, ℓ ∣ n) ∧
    (∏ ℓ ∈ J, ℓ).totient = ∏ ℓ ∈ J, (ℓ - 1) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have haP : a.Prime := hP a (hJP (mem_insert_self a s))
      have hsP : s ⊆ P := fun x hx => hJP (mem_insert_of_mem hx)
      rcases ih hsP with ⟨ih_dvd, ih_tot⟩
      have hcop : Nat.Coprime a (∏ ℓ ∈ s, ℓ) := by
        refine Nat.Coprime.prod_right fun b hb => ?_
        have hbP : b.Prime := hP b (hsP hb)
        have hne : a ≠ b := fun h => ha (h ▸ hb)
        exact haP.coprime_iff_not_dvd.mpr fun hdvd =>
          hne ((Nat.prime_dvd_prime_iff_eq haP hbP).mp hdvd)
      constructor
      · intro n
        rw [prod_insert ha]
        constructor
        · intro hdvd ℓ hℓ
          rcases mem_insert.mp hℓ with rfl | hℓs
          · exact dvd_trans (dvd_mul_right a _) hdvd
          · exact (ih_dvd n).mp (dvd_trans (dvd_mul_left _ a) hdvd) ℓ hℓs
        · intro hall
          exact hcop.mul_dvd_of_dvd_of_dvd (hall a (mem_insert_self a s))
            ((ih_dvd n).mpr fun ℓ hℓs => hall ℓ (mem_insert_of_mem hℓs))
      · rw [prod_insert ha, prod_insert ha, Nat.totient_mul hcop,
          Nat.totient_prime haP, ih_tot]

private lemma prod_one_sub_eq_sum_powerset {ι : Type*} (P : Finset ι) (f : ι → ℝ) :
    (∏ ℓ ∈ P, (1 - f ℓ)) =
      ∑ J ∈ P.powerset, (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, f ℓ := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [prod_insert ha, ih, powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [disjoint_left]
        intro J hJ1 hJ2
        rcases mem_image.mp hJ2 with ⟨I, _, rfl⟩
        exact ha (mem_powerset.mp hJ1 (mem_insert_self a I))
      have hinj : ∀ I₁ ∈ s.powerset, ∀ I₂ ∈ s.powerset,
          insert a I₁ = insert a I₂ → I₁ = I₂ := by
        intro I₁ h1 I₂ h2 heq
        have ha1 : a ∉ I₁ := fun h => ha (mem_powerset.mp h1 h)
        have ha2 : a ∉ I₂ := fun h => ha (mem_powerset.mp h2 h)
        have h := congrArg (fun X : Finset ι => X.erase a) heq
        simpa [erase_insert ha1, erase_insert ha2] using h
      rw [sum_union hdisj, sum_image hinj]
      have himg :
          ∑ I ∈ s.powerset, (-1 : ℝ) ^ (insert a I).card * ∏ ℓ ∈ insert a I, f ℓ =
            (-f a) * ∑ I ∈ s.powerset, (-1 : ℝ) ^ I.card * ∏ ℓ ∈ I, f ℓ := by
        rw [mul_sum]
        refine sum_congr rfl fun I hI => ?_
        have haI : a ∉ I := fun h => ha (mem_powerset.mp hI h)
        rw [card_insert_of_notMem haI, prod_insert haI, pow_succ]
        ring
      rw [himg]
      ring

private lemma two_term_binomial_le {x W : ℝ} (hx : 0 ≤ x) (hW : 0 ≤ W) (k : ℕ) :
    W ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * x * W ^ k ≤ (x + W) ^ (k + 1) := by
  induction k with
  | zero => simp; linarith
  | succ j ih =>
      have h1 : (x + W) * (W ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * x * W ^ j) ≤
          (x + W) ^ (j + 1 + 1) := by
        rw [pow_succ' (x + W) (j + 1)]
        exact mul_le_mul_of_nonneg_left ih (add_nonneg hx hW)
      have hextra : 0 ≤ ((j + 1 : ℕ) : ℝ) * x ^ 2 * W ^ j := by positivity
      have h2 :
          W ^ (j + 1 + 1) + ((j + 1 + 1 : ℕ) : ℝ) * x * W ^ (j + 1) +
              ((j + 1 : ℕ) : ℝ) * x ^ 2 * W ^ j =
            (x + W) * (W ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * x * W ^ j) := by
        push_cast; ring
      linarith only [h1, hextra, h2]

private lemma sum_powersetCard_prod_le_pow_div_factorial (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ ℓ ∈ P, 0 ≤ w ℓ) :
    ∀ k : ℕ,
      (∑ J ∈ P.powersetCard k, ∏ ℓ ∈ J, w ℓ) ≤
        (∑ ℓ ∈ P, w ℓ) ^ k / (Nat.factorial k : ℝ) := by
  induction P using Finset.induction_on with
  | empty =>
      intro k
      rcases k with _ | j
      · simp
      · simp [powersetCard_empty]
  | insert a s ha ih =>
      intro k
      have hwa : 0 ≤ w a := hw a (mem_insert_self a s)
      have hws : ∀ ℓ ∈ s, 0 ≤ w ℓ := fun ℓ hℓ => hw ℓ (mem_insert_of_mem hℓ)
      have hW_nn : 0 ≤ ∑ ℓ ∈ s, w ℓ := sum_nonneg hws
      rcases k with _ | j
      · simp
      · rw [powersetCard_succ_insert ha, sum_insert ha]
        have hdisj :
            Disjoint (s.powersetCard (j + 1)) ((s.powersetCard j).image (insert a)) := by
          rw [disjoint_left]
          intro J hJ1 hJ2
          rcases mem_image.mp hJ2 with ⟨I, _, rfl⟩
          exact ha ((mem_powersetCard.mp hJ1).1 (mem_insert_self a I))
        have hinj : ∀ I₁ ∈ s.powersetCard j, ∀ I₂ ∈ s.powersetCard j,
            insert a I₁ = insert a I₂ → I₁ = I₂ := by
          intro I₁ h1 I₂ h2 heq
          have ha1 : a ∉ I₁ := fun h => ha ((mem_powersetCard.mp h1).1 h)
          have ha2 : a ∉ I₂ := fun h => ha ((mem_powersetCard.mp h2).1 h)
          have h := congrArg (fun X : Finset ℕ => X.erase a) heq
          simpa [erase_insert ha1, erase_insert ha2] using h
        rw [sum_union hdisj, sum_image hinj]
        have himg :
            ∑ I ∈ s.powersetCard j, ∏ ℓ ∈ insert a I, w ℓ =
              w a * ∑ I ∈ s.powersetCard j, ∏ ℓ ∈ I, w ℓ := by
          rw [mul_sum]
          refine sum_congr rfl fun I hI => ?_
          have haI : a ∉ I := fun h => ha ((mem_powersetCard.mp hI).1 h)
          exact prod_insert haI
        rw [himg]
        have ih1 := ih hws (j + 1)
        have ih0 := mul_le_mul_of_nonneg_left (ih hws j) hwa
        have hfac_pos : (0 : ℝ) < (Nat.factorial (j + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (j + 1)
        have hfac_j_ne : (Nat.factorial j : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.factorial_pos j).ne'
        calc
          (∑ J ∈ s.powersetCard (j + 1), ∏ ℓ ∈ J, w ℓ) +
              w a * ∑ I ∈ s.powersetCard j, ∏ ℓ ∈ I, w ℓ
            ≤ (∑ ℓ ∈ s, w ℓ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) +
                w a * ((∑ ℓ ∈ s, w ℓ) ^ j / (Nat.factorial j : ℝ)) :=
              add_le_add ih1 ih0
          _ = ((∑ ℓ ∈ s, w ℓ) ^ (j + 1) +
                ((j + 1 : ℕ) : ℝ) * w a * (∑ ℓ ∈ s, w ℓ) ^ j) /
              (Nat.factorial (j + 1) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
              field_simp [hfac_j_ne]
              ring
          _ ≤ (w a + ∑ ℓ ∈ s, w ℓ) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) :=
              div_le_div_of_nonneg_right (two_term_binomial_le hwa hW_nn j) hfac_pos.le

private lemma div_three_pow_le_factorial (k : ℕ) :
    ((k : ℝ) / 3) ^ k ≤ (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ j ih =>
      rcases j with _ | m
      · norm_num
      · set n : ℕ := m + 1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_pos m)
        have hratio : ((n + 1 : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
          have h1 : (n + 1 : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
            field_simp [hn_pos.ne']
          rw [h1]
          calc
            (1 + 1 / (n : ℝ)) ^ n
              ≤ Real.exp (1 / (n : ℝ)) ^ n :=
                pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) n
            _ = Real.exp 1 := by
                rw [← Real.exp_nat_mul, mul_one_div, div_self hn_pos.ne']
            _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have hstep : (((n + 1 : ℕ) : ℝ) / 3) ^ (n + 1) ≤
            ((n + 1 : ℕ) : ℝ) * (((n : ℝ) / 3) ^ n) := by
          have hpow_le : ((n + 1 : ℝ)) ^ n ≤ 3 * (n : ℝ) ^ n := by
            have hdiv := (div_le_iff₀ (pow_pos hn_pos n)).mp
              (by rwa [div_pow] at hratio)
            linarith only [hdiv]
          push_cast
          rw [div_pow, div_pow, pow_succ' (n + 1 : ℝ) n, pow_succ' (3 : ℝ) n]
          have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
          calc
            ((n + 1 : ℝ) * (n + 1 : ℝ) ^ n) / (3 * (3 : ℝ) ^ n)
              ≤ ((n + 1 : ℝ) * (3 * (n : ℝ) ^ n)) / (3 * (3 : ℝ) ^ n) := by
                refine div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
            _ = (n + 1 : ℝ) * ((n : ℝ) ^ n / (3 : ℝ) ^ n) := by
                field_simp [h3pow_pos.ne']
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma abs_euler_sub_bonferroni_le_two_pow (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ ℓ ∈ P, 0 ≤ w ℓ) (K : ℕ)
    (hKW : 6 * (∑ ℓ ∈ P, w ℓ) ≤ (K : ℝ)) :
    |(∏ ℓ ∈ P, (1 - w ℓ)) -
        (∑ J ∈ P.powerset.filter (fun J => J.card ≤ K),
          (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, w ℓ)| ≤
      (1 / 2 : ℝ) ^ K := by
  rw [prod_one_sub_eq_sum_powerset P w]
  have hpart := (sum_filter_add_sum_filter_not P.powerset (fun J => J.card ≤ K)
    (fun J => (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, w ℓ)).symm
  have hdiff :
      (∑ J ∈ P.powerset, (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, w ℓ) -
          (∑ J ∈ P.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, w ℓ) =
        ∑ J ∈ P.powerset.filter (fun J => ¬ J.card ≤ K),
          (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, w ℓ := by
    linarith only [hpart]
  rw [hdiff]
  set W : ℝ := ∑ ℓ ∈ P, w ℓ
  have hW_nn : 0 ≤ W := sum_nonneg hw
  by_cases hKP : P.card ≤ K
  · have hemp : P.powerset.filter (fun J => ¬ J.card ≤ K) = ∅ := by
      rw [filter_eq_empty_iff]
      intro J hJ
      exact not_not.mpr ((card_le_card (mem_powerset.mp hJ)).trans hKP)
    rw [hemp, sum_empty, abs_zero]
    positivity
  · rw [not_le] at hKP
    have hbiU :
        P.powerset.filter (fun J => ¬ J.card ≤ K) =
          (Icc (K + 1) P.card).biUnion (fun k => P.powersetCard k) := by
      ext J
      simp only [mem_filter, mem_powerset, not_le, mem_biUnion, mem_Icc, mem_powersetCard]
      constructor
      · rintro ⟨hJP, hKJ⟩
        exact ⟨J.card, ⟨by omega, card_le_card hJP⟩, hJP, rfl⟩
      · rintro ⟨k, ⟨hKk, _⟩, hJP, rfl⟩
        exact ⟨hJP, by omega⟩
    have hdisj :
        (↑(Icc (K + 1) P.card) : Set ℕ).PairwiseDisjoint (fun k => P.powersetCard k) := by
      intro k₁ _ k₂ _ hne
      rw [disjoint_left]
      intro J h1 h2
      exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    calc
      |∑ J ∈ P.powerset.filter (fun J => ¬ J.card ≤ K),
          (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, w ℓ|
        ≤ ∑ J ∈ P.powerset.filter (fun J => ¬ J.card ≤ K), ∏ ℓ ∈ J, w ℓ := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
            have hJP := mem_powerset.mp (mem_filter.mp hJ).1
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Finset.prod_nonneg fun ℓ hℓ => hw ℓ (hJP hℓ))]
      _ = ∑ k ∈ Icc (K + 1) P.card, ∑ J ∈ P.powersetCard k, ∏ ℓ ∈ J, w ℓ := by
            rw [hbiU, sum_biUnion hdisj]
      _ ≤ ∑ k ∈ Icc (K + 1) P.card, (1 / 2 : ℝ) ^ k := by
            refine sum_le_sum fun k hk => ?_
            have hkK : K + 1 ≤ k := (mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
              exact_mod_cast Nat.factorial_pos k
            have hWk : W ≤ (1 / 2 : ℝ) * ((k : ℝ) / 3) := by
              have hKr : (K : ℝ) < (k : ℝ) := by exact_mod_cast hkK
              linarith only [hKW, hKr]
            calc
              ∑ J ∈ P.powersetCard k, ∏ ℓ ∈ J, w ℓ
                ≤ W ^ k / (Nat.factorial k : ℝ) :=
                  sum_powersetCard_prod_le_pow_div_factorial P w hw k
              _ ≤ (((1 / 2 : ℝ) * ((k : ℝ) / 3)) ^ k) / (((k : ℝ) / 3) ^ k) := by
                  have hnum : W ^ k ≤ ((1 / 2 : ℝ) * ((k : ℝ) / 3)) ^ k :=
                    pow_le_pow_left₀ hW_nn hWk k
                  have hden : ((k : ℝ) / 3) ^ k ≤ (Nat.factorial k : ℝ) :=
                    div_three_pow_le_factorial k
                  exact div_le_div hnum (by positivity) (by positivity) hden
              _ = (1 / 2 : ℝ) ^ k := by
                  rw [mul_pow]
                  have hd_ne : ((k : ℝ) / 3) ^ k ≠ 0 := pow_ne_zero k (by positivity)
                  exact mul_div_cancel_right₀ _ hd_ne
      _ ≤ (1 / 2 : ℝ) ^ K := by
            have hstep : ∀ k : ℕ, (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) - (1 / 2 : ℝ) ^ k := by
              intro k
              rcases k with _ | j
              · norm_num
              · simp only [Nat.add_sub_cancel, pow_succ]
                ring
            have htele : ∀ M : ℕ, K ≤ M →
                ∑ k ∈ Icc (K + 1) M, (1 / 2 : ℝ) ^ k =
                  (1 / 2 : ℝ) ^ K - (1 / 2 : ℝ) ^ M := by
              intro M hKM
              induction M, hKM using Nat.le_induction with
              | base => simp
              | succ m hKm ih =>
                  have hsplit_Icc :
                      Icc (K + 1) (m + 1) = insert (m + 1) (Icc (K + 1) m) := by
                    ext x; simp only [mem_Icc, mem_insert]; omega
                  have hnot : m + 1 ∉ Icc (K + 1) m := by simp [mem_Icc]
                  rw [hsplit_Icc, sum_insert hnot, ih]
                  have hs := hstep (m + 1)
                  simp only [Nat.add_sub_cancel] at hs
                  linarith only [hs]
            rw [htele P.card hKP.le]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ P.card := by positivity
            linarith only [hnn]

private lemma sum_inv_sq_Icc_le_four_div {K R : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Icc K R, (4 : ℝ) / (k : ℝ) ^ 2 ≤ 4 / ((K : ℝ) - 1) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (4 : ℝ) / (k : ℝ) ^ 2 ≤ 4 / ((k : ℝ) - 1) - 4 / (k : ℝ) := by
    intro k hk
    have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith only [hkr]
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hkr]
    rw [div_sub_div _ _ hk1.ne' hk0.ne',
      div_le_div_iff₀ (sq_pos_of_pos hk0) (mul_pos hk1 hk0)]
    nlinarith only [hkr]
  by_cases hKR : K ≤ R
  · refine (sum_le_sum fun k hk => hstep k (hK.trans (mem_Icc.mp hk).1)).trans ?_
    have htele : ∀ M : ℕ, K ≤ M →
        ∑ k ∈ Icc K M, (4 / ((k : ℝ) - 1) - 4 / (k : ℝ)) =
          4 / ((K : ℝ) - 1) - 4 / (M : ℝ) := by
      intro M hKM
      induction M, hKM using Nat.le_induction with
      | base =>
          rw [Icc_self, sum_singleton]
      | succ m hKm ih =>
          have hsplit : Icc K (m + 1) = insert (m + 1) (Icc K m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hnot : m + 1 ∉ Icc K m := by simp [mem_Icc]
          rw [hsplit, sum_insert hnot, ih]
          push_cast
          ring
    rw [htele R hKR]
    have hR_nn : 0 ≤ 4 / (R : ℝ) := by positivity
    linarith only [hR_nn]
  · rw [Icc_eq_empty hKR, sum_empty]
    have hKr : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    positivity

/-- **Unconditional Subpower Euler-Density Asymptotic:**
for all `0 < α < β < 1`, `δ_{α, β}(T) * (log T)^(β - α) → 1` as `T → ∞`. -/
theorem tendsto_puncturedEulerDensity_mul_rpow_log {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (_hβ1 : β < 1) :
    Tendsto (fun T : ℕ => puncturedEulerDensity α β T * Real.log (T : ℝ) ^ (β - α))
      atTop (𝓝 1) := by
  have hlog_atTop : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLα_atTop : Tendsto (fun T : ℕ => Real.log (T : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα0).comp hlog_atTop
  have hLβ_atTop : Tendsto (fun T : ℕ => Real.log (T : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop (lt_trans hα0 hαβ)).comp hlog_atTop
  have hexpα_atTop : Tendsto (fun T : ℕ => Real.exp (Real.log (T : ℝ) ^ α)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hLα_atTop
  have hexpβ_atTop : Tendsto (fun T : ℕ => Real.exp (Real.log (T : ℝ) ^ β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hLβ_atTop
  -- (1) Unpunctured prime reciprocal sum via Mertens' second theorem
  have hunp_tendsto :
      Tendsto (fun T : ℕ =>
          (∑ ℓ ∈ unpuncturedSubpowerBand α β T, 1 / (ℓ : ℝ)) -
            (β - α) * Real.log (Real.log (T : ℝ)))
        atTop (𝓝 0) := by
    have hmβ := RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hexpβ_atTop
    have hmα := RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hexpα_atTop
    have hsub := hmβ.sub hmα
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 2, hexpα_atTop.eventually_ge_atTop 4]
      with T hL2 hexp4
    dsimp only [Function.comp_apply]
    set L := Real.log (T : ℝ)
    have hL_pos : 0 < L := by linarith only [hL2]
    have hL1 : 1 < L := by linarith only [hL2]
    have hα_lt_β : L ^ α < L ^ β := Real.rpow_lt_rpow_of_exponent_lt hL1 hαβ
    have hexp_le : Real.exp (L ^ α) ≤ Real.exp (L ^ β) := Real.exp_le_exp.mpr hα_lt_β.le
    have hfl_le : ⌊Real.exp (L ^ α)⌋₊ ≤ ⌊Real.exp (L ^ β)⌋₊ := Nat.floor_le_floor hexp_le
    have hband_eq :
        (∑ ℓ ∈ unpuncturedSubpowerBand α β T, 1 / (ℓ : ℝ)) =
          RHTower.primeRecipSum ⌊Real.exp (L ^ β)⌋₊ -
            RHTower.primeRecipSum ⌊Real.exp (L ^ α)⌋₊ := by
      unfold RHTower.primeRecipSum RHTower.primeRecipWeight unpuncturedSubpowerBand
      have hsplit : Icc 0 ⌊Real.exp (L ^ β)⌋₊ =
          Icc 0 ⌊Real.exp (L ^ α)⌋₊ ∪ Ioc ⌊Real.exp (L ^ α)⌋₊ ⌊Real.exp (L ^ β)⌋₊ := by
        ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
      have hdisj : Disjoint (Icc 0 ⌊Real.exp (L ^ α)⌋₊)
          (Ioc ⌊Real.exp (L ^ α)⌋₊ ⌊Real.exp (L ^ β)⌋₊) := by
        rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
      rw [hsplit, sum_union hdisj, add_sub_cancel_left, ← sum_filter]
      have hset :
          (Icc 2 ⌊Real.exp (L ^ β)⌋₊).filter
              (fun ℓ : ℕ => ℓ.Prime ∧ Real.exp (L ^ α) < (ℓ : ℝ)) =
            (Ioc ⌊Real.exp (L ^ α)⌋₊ ⌊Real.exp (L ^ β)⌋₊).filter Nat.Prime := by
        ext ℓ
        simp only [mem_filter, mem_Icc, mem_Ioc]
        constructor
        · rintro ⟨⟨_, hle⟩, hp, hgt⟩
          refine ⟨⟨?_, hle⟩, hp⟩
          by_contra hnot
          have hℓ_le : (ℓ : ℝ) ≤ Real.exp (L ^ α) :=
            (show (ℓ : ℝ) ≤ (⌊Real.exp (L ^ α)⌋₊ : ℝ) by exact_mod_cast (not_lt.mp hnot)).trans
              (Nat.floor_le (Real.exp_pos _).le)
          linarith only [hgt, hℓ_le]
        · rintro ⟨⟨hgt_fl, hle⟩, hp⟩
          refine ⟨⟨hp.two_le, hle⟩, hp, ?_⟩
          have hlt1 := Nat.lt_floor_add_one (Real.exp (L ^ α))
          have hfl1 : (⌊Real.exp (L ^ α)⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hgt_fl)
          linarith only [hlt1, hfl1]
      rw [hset]
      exact sum_congr rfl fun _ _ => one_div _
    rw [hband_eq, Real.log_exp, Real.log_exp,
      Real.log_rpow hL_pos, Real.log_rpow hL_pos]
    ring
  -- (2) Puncturing `ℓ ∣ T` changes the prime reciprocal sum by `o(1)`
  have hpunc_tendsto :
      Tendsto (fun T : ℕ =>
          ∑ ℓ ∈ (unpuncturedSubpowerBand α β T).filter (fun ℓ => ℓ ∣ T), 1 / (ℓ : ℝ))
        atTop (𝓝 0) := by
    let m_pow : ℕ := ⌈(1 - α) / α⌉₊ + 1
    have hpow_exp :
        Tendsto (fun T : ℕ => (Real.log (T : ℝ) ^ α) ^ m_pow *
          Real.exp (-(Real.log (T : ℝ) ^ α))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m_pow).comp hLα_atTop
    refine squeeze_zero'
      (Eventually.of_forall fun T => sum_nonneg fun _ _ => by positivity) ?_ hpow_exp
    filter_upwards [hlog_atTop.eventually_gt_atTop 2, eventually_ge_atTop 2] with T hL2 hT2
    set L := Real.log (T : ℝ)
    have hL1 : 1 ≤ L := by linarith only [hL2]
    have hL_pos : 0 < L := by linarith only [hL2]
    have hT_pos : 0 < T := by omega
    let D_T := (unpuncturedSubpowerBand α β T).filter (fun ℓ => ℓ ∣ T)
    have hprod_dvd : (∏ ℓ ∈ D_T, ℓ) ∣ T := by
      have hP : ∀ ℓ ∈ D_T, ℓ.Prime := fun ℓ hℓ =>
        (mem_filter.mp (mem_filter.mp hℓ).1).2.1
      exact (prime_set_prod_dvd_iff_and_totient hP (Subset.refl D_T)).1 T |>.mpr
        fun ℓ hℓ => (mem_filter.mp hℓ).2
    have hprod_le_T : (∏ ℓ ∈ D_T, (ℓ : ℝ)) ≤ (T : ℝ) := by
      exact_mod_cast (Nat.le_of_dvd hT_pos hprod_dvd)
    have hcard_le : (D_T.card : ℝ) ≤ L ^ (1 - α) := by
      have hpow_le : Real.exp ((D_T.card : ℝ) * L ^ α) ≤ Real.exp L := by
        rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hT_pos)]
        refine (Finset.prod_const (Real.exp (L ^ α)) ▸
          prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun ℓ hℓ => ?_).trans hprod_le_T
        exact (mem_filter.mp (mem_filter.mp hℓ).1).2.2.le
      have hexp_le := Real.exp_le_exp.mp hpow_le
      have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hL_pos α
      rw [show L ^ (1 - α) = L / L ^ α by rw [Real.rpow_sub hL_pos, Real.rpow_one]]
      exact (le_div_iff₀ hLα_pos).mpr hexp_le
    have h1_sub_le : L ^ (1 - α) ≤ (L ^ α) ^ m_pow := by
      rw [← Real.rpow_natCast (L ^ α), ← Real.rpow_mul hL_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have hceil : (1 - α) / α ≤ (⌈(1 - α) / α⌉₊ : ℝ) := Nat.le_ceil _
      have hm_ge : (⌈(1 - α) / α⌉₊ : ℝ) ≤ (m_pow : ℝ) := by
        dsimp only [m_pow]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_left (hceil.trans hm_ge) hα0.le
      rwa [mul_div_cancel₀ _ hα0.ne'] at hmul
    calc
      ∑ ℓ ∈ D_T, 1 / (ℓ : ℝ)
        ≤ ∑ _ℓ ∈ D_T, Real.exp (-(L ^ α)) := by
            refine sum_le_sum fun ℓ hℓ => ?_
            have hgt := (mem_filter.mp (mem_filter.mp hℓ).1).2.2
            rw [Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos _) hgt.le
      _ = (D_T.card : ℝ) * Real.exp (-(L ^ α)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (L ^ α) ^ m_pow * Real.exp (-(L ^ α)) :=
          mul_le_mul_of_nonneg_right (hcard_le.trans h1_sub_le) (Real.exp_pos _).le
  -- (3) Higher-power Euler log-defect `∑_{ℓ ∈ 𝒫_T} (log(1 - 1/(ℓ - 1)) + 1/ℓ) → 0`
  have hdef_tendsto :
      Tendsto (fun T : ℕ =>
          ∑ ℓ ∈ subpowerPrimePool α β T,
            (Real.log (1 - 1 / ((ℓ : ℝ) - 1)) + 1 / (ℓ : ℝ)))
        atTop (𝓝 0) := by
    have hinv_zero :
        Tendsto (fun T : ℕ =>
            4 / ((⌊Real.exp (Real.log (T : ℝ) ^ α)⌋₊ : ℝ) - 1))
          atTop (𝓝 0) := by
      have hfl_top :
          Tendsto (fun T : ℕ => (⌊Real.exp (Real.log (T : ℝ) ^ α)⌋₊ : ℝ) - 1)
            atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_nat_floor_atTop.comp hexpα_atTop)).atTop_add tendsto_const_nhds
      exact Tendsto.div_atTop tendsto_const_nhds hfl_top
    refine squeeze_zero_norm' ?_ hinv_zero
    filter_upwards [hexpα_atTop.eventually_ge_atTop 4] with T hexp4
    rw [Real.norm_eq_abs]
    set K_T := ⌊Real.exp (Real.log (T : ℝ) ^ α)⌋₊
    set R_T := ⌊Real.exp (Real.log (T : ℝ) ^ β)⌋₊
    have hKT4 : 4 ≤ K_T := Nat.le_floor hexp4
    have hpt_def : ∀ ℓ ∈ subpowerPrimePool α β T,
        |Real.log (1 - 1 / ((ℓ : ℝ) - 1)) + 1 / (ℓ : ℝ)| ≤ 4 / (ℓ : ℝ) ^ 2 := by
      intro ℓ hℓ
      have hgt := (mem_filter.mp (mem_filter.mp hℓ).1).2.2
      have hℓ4 : (4 : ℝ) ≤ (ℓ : ℝ) := hexp4.trans hgt.le
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith only [hℓ4]
      have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith only [hℓ4]
      have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith only [hℓ4]
      have h1_sub_eq : 1 - 1 / ((ℓ : ℝ) - 1) = ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1) := by
        field_simp [hℓ1_pos.ne']; ring
      have hup : Real.log (1 - 1 / ((ℓ : ℝ) - 1)) + 1 / (ℓ : ℝ) ≤ 0 := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hℓ2_pos hℓ1_pos)
        rw [← h1_sub_eq] at hle
        have hinv_le : 1 / (ℓ : ℝ) ≤ 1 / ((ℓ : ℝ) - 1) :=
          one_div_le_one_div_of_le hℓ1_pos (by linarith)
        linarith only [hle, hinv_le]
      have hlo : -(4 / (ℓ : ℝ) ^ 2) ≤ Real.log (1 - 1 / ((ℓ : ℝ) - 1)) + 1 / (ℓ : ℝ) := by
        have hneg_log :
            -Real.log (((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)) =
              Real.log (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
          rw [Real.log_div hℓ2_pos.ne' hℓ1_pos.ne', Real.log_div hℓ1_pos.ne' hℓ2_pos.ne']
          ring
        have hle := Real.log_le_sub_one_of_pos (div_pos hℓ1_pos hℓ2_pos)
        have hsub1 : ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) - 1 = 1 / ((ℓ : ℝ) - 2) := by
          field_simp [hℓ2_pos.ne']; ring
        rw [← hneg_log, hsub1, ← h1_sub_eq] at hle
        have hgap : 1 / ((ℓ : ℝ) - 2) - 1 / (ℓ : ℝ) ≤ 4 / (ℓ : ℝ) ^ 2 := by
          rw [div_sub_div _ _ hℓ2_pos.ne' hℓ_pos.ne',
            div_le_div_iff₀ (mul_pos hℓ2_pos hℓ_pos) (sq_pos_of_pos hℓ_pos)]
          nlinarith only [hℓ4]
        linarith only [hle, hgap]
      rw [abs_le]
      exact ⟨hlo, by linarith [show (0 : ℝ) ≤ 4 / (ℓ : ℝ) ^ 2 by positivity]⟩
    have hsub_Icc : subpowerPrimePool α β T ⊆ Icc K_T R_T := by
      intro ℓ hℓ
      rcases mem_filter.mp (mem_filter.mp hℓ).1 with ⟨hIcc, _, hgt⟩
      exact mem_Icc.mpr ⟨Nat.le_floor hgt.le, (mem_Icc.mp hIcc).2⟩
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt_def)).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ => by positivity).trans
      (sum_inv_sq_Icc_le_four_div (by omega : 2 ≤ K_T))
  -- Combine (1), (2), (3) and exponentiate
  have hlog_comb :
      Tendsto (fun T : ℕ =>
          (∑ ℓ ∈ subpowerPrimePool α β T,
            (Real.log (1 - 1 / ((ℓ : ℝ) - 1)) + 1 / (ℓ : ℝ))) -
          ((∑ ℓ ∈ unpuncturedSubpowerBand α β T, 1 / (ℓ : ℝ)) -
            (β - α) * Real.log (Real.log (T : ℝ))) +
          (∑ ℓ ∈ (unpuncturedSubpowerBand α β T).filter (fun ℓ => ℓ ∣ T), 1 / (ℓ : ℝ)))
        atTop (𝓝 0) := by
    simpa using (hdef_tendsto.sub hunp_tendsto).add hpunc_tendsto
  have hexp_comb := (Real.continuous_exp.tendsto 0).comp hlog_comb
  rw [Real.exp_zero] at hexp_comb
  refine hexp_comb.congr' ?_
  filter_upwards [hlog_atTop.eventually_gt_atTop 2, hexpα_atTop.eventually_ge_atTop 4]
    with T hL2 hexp4
  dsimp only [Function.comp_apply]
  have hL_pos : 0 < Real.log (T : ℝ) := by linarith only [hL2]
  have hfac_pos : ∀ ℓ ∈ subpowerPrimePool α β T, 0 < 1 - 1 / ((ℓ : ℝ) - 1) := by
    intro ℓ hℓ
    have hgt := (mem_filter.mp (mem_filter.mp hℓ).1).2.2
    have hℓ4 : (4 : ℝ) ≤ (ℓ : ℝ) := hexp4.trans hgt.le
    have h1 : 1 / ((ℓ : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hlog_δ :
      Real.log (puncturedEulerDensity α β T) =
        ∑ ℓ ∈ subpowerPrimePool α β T, Real.log (1 - 1 / ((ℓ : ℝ) - 1)) := by
    unfold puncturedEulerDensity
    exact Real.log_prod fun ℓ hℓ => (hfac_pos ℓ hℓ).ne'
  have hpunc_split :
      (∑ ℓ ∈ unpuncturedSubpowerBand α β T, 1 / (ℓ : ℝ)) =
        (∑ ℓ ∈ (unpuncturedSubpowerBand α β T).filter (fun ℓ => ℓ ∣ T), 1 / (ℓ : ℝ)) +
          ∑ ℓ ∈ subpowerPrimePool α β T, 1 / (ℓ : ℝ) := by
    unfold subpowerPrimePool
    exact (sum_filter_add_sum_filter_not (unpuncturedSubpowerBand α β T)
      (fun ℓ => ℓ ∣ T) (fun ℓ => 1 / (ℓ : ℝ))).symm
  have harg :
      (∑ ℓ ∈ subpowerPrimePool α β T,
          (Real.log (1 - 1 / ((ℓ : ℝ) - 1)) + 1 / (ℓ : ℝ))) -
        ((∑ ℓ ∈ unpuncturedSubpowerBand α β T, 1 / (ℓ : ℝ)) -
          (β - α) * Real.log (Real.log (T : ℝ))) +
        (∑ ℓ ∈ (unpuncturedSubpowerBand α β T).filter (fun ℓ => ℓ ∣ T), 1 / (ℓ : ℝ)) =
      Real.log (puncturedEulerDensity α β T) + (β - α) * Real.log (Real.log (T : ℝ)) := by
    rw [sum_add_distrib, hlog_δ, hpunc_split]
    ring
  have hδ_pos : 0 < puncturedEulerDensity α β T :=
    Finset.prod_pos hfac_pos
  rw [harg, Real.exp_add, Real.exp_log hδ_pos, ← Real.rpow_def_of_pos hL_pos, mul_comm]

private lemma nat_choose_le_pow (m : ℕ) : ∀ k : ℕ, Nat.choose m k ≤ m ^ k := by
  induction m with
  | zero =>
      intro k
      rcases k with _ | _ <;> simp
  | succ n ih =>
      intro k
      rcases k with _ | j
      · simp
      · rw [Nat.choose_succ_succ, pow_succ' (n + 1) j, add_mul, one_mul]
        have h1 : Nat.choose n j ≤ (n + 1) ^ j :=
          (ih j).trans (Nat.pow_le_pow_left (Nat.le_succ n) j)
        have h2 : Nat.choose n (j + 1) ≤ n * (n + 1) ^ j := by
          calc
            Nat.choose n (j + 1) ≤ n ^ (j + 1) := ih (j + 1)
            _ = n * n ^ j := pow_succ' n j
            _ ≤ n * (n + 1) ^ j :=
                Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) j)
        exact add_le_add h1 h2

private lemma card_powerset_le_le_exp {P : Finset ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hcard : (P.card : ℝ) ≤ Real.exp B) (K : ℕ) :
    ((P.powerset.filter (fun J => J.card ≤ K)).card : ℝ) ≤
      Real.exp ((K : ℝ) * (B + 1) + 1) := by
  have hbiU :
      P.powerset.filter (fun J => J.card ≤ K) =
        (range (K + 1)).biUnion (fun k => P.powersetCard k) := by
    ext J
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hJP, hJK⟩; exact ⟨J.card, by omega, hJP, rfl⟩
    · rintro ⟨k, hk, hJP, rfl⟩; exact ⟨hJP, by omega⟩
  have hdisj :
      (↑(range (K + 1)) : Set ℕ).PairwiseDisjoint (fun k => P.powersetCard k) := by
    intro k₁ _ k₂ _ hne
    rw [disjoint_left]
    intro J h1 h2
    exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  rw [hbiU, card_biUnion hdisj, Nat.cast_sum]
  have h1_exp : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB
  calc
    ∑ k ∈ range (K + 1), ((P.powersetCard k).card : ℝ)
      ≤ ∑ _k ∈ range (K + 1), (Real.exp B) ^ K := by
          refine sum_le_sum fun k hk => ?_
          rw [card_powersetCard]
          have hch : (Nat.choose P.card k : ℝ) ≤ (P.card : ℝ) ^ k := by
            exact_mod_cast nat_choose_le_pow P.card k
          exact (hch.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k)).trans
            (pow_le_pow_right₀ h1_exp (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    _ = ((K + 1 : ℕ) : ℝ) * Real.exp ((K : ℝ) * B) := by
          rw [sum_const, card_range, nsmul_eq_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((K : ℝ) + 1) * Real.exp ((K : ℝ) * B) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          push_cast
          exact Real.add_one_le_exp (K : ℝ)
    _ = Real.exp ((K : ℝ) * (B + 1) + 1) := by
          rw [← Real.exp_add]
          congr 1; ring

/-- **Unconditional Subpower Band-Avoidance Prime Asymptotic (`Candidate M1`):**
for all `0 < α < β < 1`, `V_{α, β}(T) / (T * (log T)^(α - β)) → 1` as `T → ∞`. -/
theorem tendsto_markAvoidancePrimeMass_div {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    Tendsto (fun T : ℕ =>
        markAvoidancePrimeMass α β T / ((T : ℝ) * Real.log (T : ℝ) ^ (α - β)))
      atTop (𝓝 1) := by
  obtain ⟨T₀, C, hC_pos, hprog⟩ := exists_abs_primeLog_progression_sub_le_power_saving
  have hδ_lim := tendsto_puncturedEulerDensity_mul_rpow_log hα0 hαβ hβ1
  have hlog_atTop : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLβ_atTop : Tendsto (fun T : ℕ => Real.log (T : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop (lt_trans hα0 hαβ)).comp hlog_atTop
  have hexpα_atTop : Tendsto (fun T : ℕ => Real.exp (Real.log (T : ℝ) ^ α)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hα0).comp hlog_atTop)
  have hexpβ_atTop : Tendsto (fun T : ℕ => Real.exp (Real.log (T : ℝ) ^ β)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hLβ_atTop
  -- Adaptive Bonferroni depth `r_T = ⌊(log T)^((1 - β)/2)⌋₊`
  let r_of : ℕ → ℕ := fun T => ⌊Real.log (T : ℝ) ^ ((1 - β) / 2)⌋₊
  -- Subpower modulus & subset-count budget `(2 r_T + 1) * ((log T)^β + 1) + 1 ≤ (1 / 200) log T`
  have hev_mod :
      ∀ᶠ T : ℕ in atTop,
        (2 * (r_of T : ℝ) + 1) * (Real.log (T : ℝ) ^ β + 1) + 1 ≤
          (1 / 200 : ℝ) * Real.log (T : ℝ) := by
    have hdiv_zero :
        Tendsto (fun T : ℕ => Real.log (T : ℝ) ^ (-((1 - β) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith only [hβ1] : 0 < (1 - β) / 2)).comp hlog_atTop
    filter_upwards [hdiv_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2400)),
      hlog_atTop.eventually_ge_atTop 400] with T hsmall hL400
    set L := Real.log (T : ℝ)
    have hL_pos : 0 < L := by linarith only [hL400]
    have hL1 : 1 ≤ L := by linarith only [hL400]
    have hr_le : (r_of T : ℝ) ≤ L ^ ((1 - β) / 2) :=
      Nat.floor_le (Real.rpow_nonneg hL_pos.le _)
    have h1_r : (1 : ℝ) ≤ L ^ ((1 - β) / 2) :=
      Real.one_le_rpow hL1 (by linarith only [hβ1])
    have h1_β : (1 : ℝ) ≤ L ^ β :=
      Real.one_le_rpow hL1 (lt_trans hα0 hαβ).le
    have hmain_le : (2 * (r_of T : ℝ) + 1) * (L ^ β + 1) ≤ (1 / 400 : ℝ) * L := by
      calc
        (2 * (r_of T : ℝ) + 1) * (L ^ β + 1)
          ≤ (3 * L ^ ((1 - β) / 2)) * (2 * L ^ β) :=
            mul_le_mul (by linarith only [hr_le, h1_r]) (by linarith only [h1_β])
              (by positivity) (by positivity)
        _ = 6 * (L ^ (-((1 - β) / 2)) * L) := by
            have hexp_id : L ^ ((1 - β) / 2) * L ^ β = L ^ (-((1 - β) / 2)) * L := by
              conv_rhs => rw [← Real.rpow_one L]
              rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
              congr 1; ring
            calc
              (3 * L ^ ((1 - β) / 2)) * (2 * L ^ β)
                = 6 * (L ^ ((1 - β) / 2) * L ^ β) := by ring
              _ = 6 * (L ^ (-((1 - β) / 2)) * L) := by rw [hexp_id]
        _ ≤ 6 * ((1 / 2400 : ℝ) * L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall.le hL_pos.le) (by norm_num)
        _ = (1 / 400 : ℝ) * L := by ring
    linarith only [hmain_le, hL400]
  -- `6 * W_T ≤ 2 * r_T` eventually via Mertens' second theorem
  have hev_W :
      ∀ᶠ T : ℕ in atTop,
        6 * (∑ ℓ ∈ subpowerPrimePool α β T, 1 / ((ℓ : ℝ) - 1)) ≤ 2 * (r_of T : ℝ) := by
    have hmβ := (RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hexpβ_atTop).eventually
      (lt_mem_nhds (by linarith : RHTower.mertensSecondConstant < RHTower.mertensSecondConstant + 1))
    have hlog_little :=
      (isLittleO_log_rpow_atTop (by linarith only [hβ1] : 0 < (1 - β) / 2)).bound
        (c := (1 / 24 : ℝ)) (by norm_num)
    have hpow_big :=
      ((tendsto_rpow_atTop (by linarith only [hβ1] : 0 < (1 - β) / 2)).comp hlog_atTop).eventually_ge_atTop
        (24 * (|RHTower.mertensSecondConstant| + 3))
    filter_upwards [hmβ, hlog_atTop.eventually hlog_little, hpow_big,
      hlog_atTop.eventually_gt_atTop 2] with T hm hll hbig hL2
    dsimp only [Function.comp_apply] at hm
    set L := Real.log (T : ℝ)
    have hL_pos : 0 < L := by linarith only [hL2]
    have hL1 : 1 < L := by linarith only [hL2]
    rw [Real.log_exp, Real.log_rpow hL_pos] at hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hL1.le),
      abs_of_nonneg (Real.rpow_nonneg hL_pos.le _)] at hll
    have hW_le_recip :
        (∑ ℓ ∈ subpowerPrimePool α β T, 1 / ((ℓ : ℝ) - 1)) ≤
          2 * RHTower.primeRecipSum ⌊Real.exp (L ^ β)⌋₊ := by
      have hpt : ∀ ℓ ∈ subpowerPrimePool α β T,
          1 / ((ℓ : ℝ) - 1) ≤ 2 * RHTower.primeRecipWeight ℓ := by
        intro ℓ hℓ
        have hp : ℓ.Prime := (mem_filter.mp (mem_filter.mp hℓ).1).2.1
        have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
        have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith only [hℓ2]
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith only [hℓ2]
        unfold RHTower.primeRecipWeight
        rw [if_pos hp, ← one_div, mul_one_div, div_le_div_iff₀ hℓ1_pos hℓ_pos]
        linarith only [hℓ2]
      have hsub : subpowerPrimePool α β T ⊆ Icc 0 ⌊Real.exp (L ^ β)⌋₊ := by
        intro ℓ hℓ
        have hI := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hℓ).1).1)
        exact mem_Icc.mpr ⟨Nat.zero_le ℓ, hI.2⟩
      calc
        ∑ ℓ ∈ subpowerPrimePool α β T, 1 / ((ℓ : ℝ) - 1)
          ≤ ∑ ℓ ∈ subpowerPrimePool α β T, 2 * RHTower.primeRecipWeight ℓ := sum_le_sum hpt
        _ ≤ ∑ ℓ ∈ Icc 0 ⌊Real.exp (L ^ β)⌋₊, 2 * RHTower.primeRecipWeight ℓ :=
            sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
              unfold RHTower.primeRecipWeight; split_ifs <;> positivity
        _ = 2 * RHTower.primeRecipSum ⌊Real.exp (L ^ β)⌋₊ := by
            unfold RHTower.primeRecipSum; rw [← mul_sum]
    have hm_abs : RHTower.mertensSecondConstant ≤ |RHTower.mertensSecondConstant| := le_abs_self _
    have hβ_log : β * Real.log L ≤ Real.log L :=
      mul_le_of_le_one_left (Real.log_nonneg hL1.le) hβ1.le
    have hr_gt : L ^ ((1 - β) / 2) - 1 < (r_of T : ℝ) := by
      have hlt := Nat.lt_floor_add_one (L ^ ((1 - β) / 2))
      linarith only [hlt]
    linarith only [hW_le_recip, hm, hm_abs, hβ_log, hll, hbig, hr_gt]
  -- Error rates `(1/2)^(2 * r_T) * L^(β - α) → 0` and `C * T^(-3/200) * L^(3 + β - α) → 0`
  have herr_tail :
      Tendsto (fun T : ℕ => (1 / 2 : ℝ) ^ (2 * r_of T) * Real.log (T : ℝ) ^ (β - α))
        atTop (𝓝 0) := by
    let m_tail : ℕ := ⌈(β - α) / ((1 - β) / 2)⌉₊ + 1
    have hexp_decay :
        Tendsto (fun T : ℕ =>
            (Real.log 2 * Real.log (T : ℝ) ^ ((1 - β) / 2)) ^ m_tail *
              Real.exp (-(Real.log 2 * Real.log (T : ℝ) ^ ((1 - β) / 2))))
          atTop (𝓝 0) := by
      have harg_top :
          Tendsto (fun T : ℕ => Real.log 2 * Real.log (T : ℝ) ^ ((1 - β) / 2)) atTop atTop :=
        ((tendsto_rpow_atTop (by linarith only [hβ1])).comp hlog_atTop).const_mul_atTop
          (Real.log_pos one_lt_two)
      exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m_tail).comp harg_top
    have hscaled := hexp_decay.const_mul (4 * (Real.log 2)⁻¹ ^ m_tail)
    rw [mul_zero] at hscaled
    refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hscaled
    filter_upwards [hlog_atTop.eventually_gt_atTop 2] with T hL2
    set L := Real.log (T : ℝ)
    have hL_pos : 0 < L := by linarith only [hL2]
    have hL1 : 1 ≤ L := by linarith only [hL2]
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2r_ge : 2 * L ^ ((1 - β) / 2) - 2 ≤ (2 * r_of T : ℝ) := by
      have hlt := Nat.lt_floor_add_one (L ^ ((1 - β) / 2))
      push_cast
      linarith only [hlt]
    have hpow_half :
        (1 / 2 : ℝ) ^ (2 * r_of T) ≤ 4 * Real.exp (-(Real.log 2 * L ^ ((1 - β) / 2))) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos,
        ← Real.exp_neg, show -(Real.log 2 * ((2 * r_of T : ℕ) : ℝ)) =
          Real.log 2 * (-(2 * (r_of T : ℝ))) by push_cast; ring]
      have hle_exp :
          Real.log 2 * (-(2 * (r_of T : ℝ))) ≤
            Real.log 2 * 2 - Real.log 2 * L ^ ((1 - β) / 2) := by
        have h1 : -(2 * (r_of T : ℝ)) ≤ 2 - 2 * L ^ ((1 - β) / 2) := by linarith only [h2r_ge]
        have h2 : 2 - 2 * L ^ ((1 - β) / 2) ≤ 2 - L ^ ((1 - β) / 2) := by
          have : 0 ≤ L ^ ((1 - β) / 2) := Real.rpow_nonneg hL_pos.le _
          linarith only [this]
        have hm := mul_le_mul_of_nonneg_left (h1.trans h2) hl2_pos.le
        linarith only [hm]
      calc
        Real.exp (Real.log 2 * (-(2 * (r_of T : ℝ))))
          ≤ Real.exp (Real.log 2 * 2 - Real.log 2 * L ^ ((1 - β) / 2)) :=
            Real.exp_le_exp.mpr hle_exp
        _ = Real.exp (Real.log 2 * 2) * Real.exp (-(Real.log 2 * L ^ ((1 - β) / 2))) := by
            rw [sub_eq_add_neg, Real.exp_add]
        _ = 4 * Real.exp (-(Real.log 2 * L ^ ((1 - β) / 2))) := by
            have h4 : Real.exp (Real.log 2 * 2) = 4 := by
              rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
            rw [h4]
    have hLpow_le : L ^ (β - α) ≤ (L ^ ((1 - β) / 2)) ^ m_tail := by
      rw [← Real.rpow_natCast (L ^ ((1 - β) / 2)), ← Real.rpow_mul hL_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      have hden_pos : 0 < (1 - β) / 2 := by linarith only [hβ1]
      have hceil : (β - α) / ((1 - β) / 2) ≤ (⌈(β - α) / ((1 - β) / 2)⌉₊ : ℝ) := Nat.le_ceil _
      have hm_ge : (⌈(β - α) / ((1 - β) / 2)⌉₊ : ℝ) ≤ (m_tail : ℝ) := by
        dsimp only [m_tail]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_left (hceil.trans hm_ge) hden_pos.le
      rwa [mul_div_cancel₀ _ hden_pos.ne'] at hmul
    calc
      (1 / 2 : ℝ) ^ (2 * r_of T) * L ^ (β - α)
        ≤ (4 * Real.exp (-(Real.log 2 * L ^ ((1 - β) / 2)))) *
            ((L ^ ((1 - β) / 2)) ^ m_tail) :=
          mul_le_mul hpow_half hLpow_le (Real.rpow_nonneg hL_pos.le _) (by positivity)
      _ = (4 * (Real.log 2)⁻¹ ^ m_tail) *
            ((Real.log 2 * L ^ ((1 - β) / 2)) ^ m_tail *
              Real.exp (-(Real.log 2 * L ^ ((1 - β) / 2)))) := by
          rw [mul_pow]
          have hl2_ne : (Real.log 2) ^ m_tail ≠ 0 := pow_ne_zero m_tail hl2_pos.ne'
          rw [← inv_pow]
          field_simp [hl2_ne]
  have herr_prog :
      Tendsto (fun T : ℕ =>
          C * (T : ℝ) ^ (-(3 / 200 : ℝ)) * Real.log (T : ℝ) ^ (3 + β - α))
        atTop (𝓝 0) := by
    have h_o := (isLittleO_log_rpow_atTop (r := (3 / 800 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
    have hpow4 := (h_o.pow 4).const_mul C
    simp only [zero_pow (by norm_num : 4 ≠ 0), mul_zero] at hpow4
    refine squeeze_zero' (Eventually.of_forall fun T => by
        by_cases hT0 : T = 0
        · subst hT0; simp
        · have hTp : (0 : ℝ) < T := by exact_mod_cast (Nat.pos_of_ne_zero hT0)
          have hLp : 0 ≤ Real.log (T : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hT0))
          positivity)
      ?_ (hpow4.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hlog_atTop.eventually_gt_atTop 2, eventually_ge_atTop 3] with T hL2 hT3
    dsimp only [Function.comp_apply]
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hL1 : 1 ≤ Real.log (T : ℝ) := by linarith only [hL2]
    have hL_exp : Real.log (T : ℝ) ^ (3 + β - α) ≤ Real.log (T : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hα0, hβ1])
    calc
      C * (T : ℝ) ^ (-(3 / 200 : ℝ)) * Real.log (T : ℝ) ^ (3 + β - α)
        ≤ C * (T : ℝ) ^ (-(3 / 200 : ℝ)) * Real.log (T : ℝ) ^ (4 : ℕ) :=
          mul_le_mul_of_nonneg_left hL_exp (by positivity)
      _ = C * (Real.log (T : ℝ) / (T : ℝ) ^ (3 / 800 : ℝ)) ^ 4 := by
          rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ (3 / 800 : ℝ)),
            ← Real.rpow_mul hT_pos.le, Real.rpow_neg hT_pos.le]
          norm_num
          ring
  -- Assemble the Bonferroni pinch
  have hupper_lim :
      Tendsto (fun T : ℕ =>
          puncturedEulerDensity α β T * Real.log (T : ℝ) ^ (β - α) +
            ((1 / 2 : ℝ) ^ (2 * r_of T) * Real.log (T : ℝ) ^ (β - α) +
              C * (T : ℝ) ^ (-(3 / 200 : ℝ)) * Real.log (T : ℝ) ^ (3 + β - α)))
        atTop (𝓝 1) := by
    simpa using hδ_lim.add (herr_tail.add herr_prog)
  have hlower_lim :
      Tendsto (fun T : ℕ =>
          puncturedEulerDensity α β T * Real.log (T : ℝ) ^ (β - α) -
            ((1 / 2 : ℝ) ^ (2 * r_of T) * Real.log (T : ℝ) ^ (β - α) +
              C * (T : ℝ) ^ (-(3 / 200 : ℝ)) * Real.log (T : ℝ) ^ (3 + β - α)))
        atTop (𝓝 1) := by
    simpa using hδ_lim.sub (herr_tail.add herr_prog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · -- Lower Bonferroni inequality (`K = 2 * r_T + 1`)
    filter_upwards [eventually_ge_atTop (max T₀ 16), hev_mod, hev_W,
      hexpα_atTop.eventually_ge_atTop 4, hlog_atTop.eventually_gt_atTop 2]
      with T hT0 hmod hW hexp4 hL2
    set P_T := subpowerPrimePool α β T
    set L := Real.log (T : ℝ)
    set K := 2 * r_of T + 1
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hL_pos : 0 < L := by linarith only [hL2]
    have hP_prime : ∀ ℓ ∈ P_T, ℓ.Prime := fun ℓ hℓ =>
      (mem_filter.mp (mem_filter.mp hℓ).1).2.1
    have hP_not_dvd : ∀ ℓ ∈ P_T, ¬ ℓ ∣ T := fun ℓ hℓ => (mem_filter.mp hℓ).2
    -- Lower Bonferroni sum for `V_{α, β}(T)`
    have hV_ge :
        (∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card *
              ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                Real.log (p : ℝ)) ≤
          markAvoidancePrimeMass α β T := by
      unfold markAvoidancePrimeMass markAvoidancePrimes
      rw [sum_filter]
      have hpt : ∀ p ∈ (Ico 1 T).filter Nat.Prime,
          (∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
              (-1 : ℝ) ^ J.card *
                (if (∏ ℓ ∈ J, ℓ) ∣ T - p then Real.log (p : ℝ) else 0)) ≤
            (if ∀ ℓ ∈ P_T, ¬ ℓ ∣ T - p then Real.log (p : ℝ) else 0) := by
        intro p hp
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
        have hbonf := (bonferroni_finset_sandwich P_T (T - p) (r_of T)).1
        have hmul := mul_le_mul_of_nonneg_right hbonf hlogp_nn
        rw [sum_mul] at hmul
        refine (le_of_eq ?_).trans (hmul.trans_eq (by split_ifs <;> simp))
        refine sum_congr rfl fun J hJ => ?_
        have hdvd_eq :=
          (prime_set_prod_dvd_iff_and_totient hP_prime (mem_powerset.mp (mem_filter.mp hJ).1)).1
            (T - p)
        by_cases hall : ∀ ℓ ∈ J, ℓ ∣ T - p
        · rw [if_pos hall, if_pos (hdvd_eq.mpr hall)]; ring
        · rw [if_neg hall, if_neg (fun h => hall (hdvd_eq.mp h))]; ring
      refine (le_of_eq ?_).trans (sum_le_sum hpt)
      symm
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [sum_filter, mul_sum]
    have hJ_prog : ∀ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
        |(∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
            Real.log (p : ℝ)) -
          (T : ℝ) * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))| ≤
          C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3 := by
      intro J hJ
      rcases mem_filter.mp hJ with ⟨hJP_mem, hJK⟩
      have hJP := mem_powerset.mp hJP_mem
      set d_J : ℕ := ∏ ℓ ∈ J, ℓ
      have hd1 : 1 ≤ d_J := Finset.prod_pos fun ℓ hℓ => (hP_prime ℓ (hJP hℓ)).pos
      have hcopT : Nat.Coprime T d_J :=
        Nat.Coprime.prod_right fun ℓ hℓ =>
          ((hP_prime ℓ (hJP hℓ)).coprime_iff_not_dvd.mpr (hP_not_dvd ℓ (hJP hℓ))).symm
      have hd_ub : (d_J : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := by
        have hprod_exp : (d_J : ℝ) ≤ Real.exp ((K : ℝ) * L ^ β) := by
          push_cast
          rw [Real.exp_nat_mul]
          refine (prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun ℓ hℓ => ?_).trans_eq
            (Finset.prod_const _)
          have hI := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hJP hℓ)).1).1).2
          exact (show (ℓ : ℝ) ≤ (⌊Real.exp (L ^ β)⌋₊ : ℝ) by exact_mod_cast hI).trans
            (Nat.floor_le (Real.exp_pos _).le)
        have hK_exp : (K : ℝ) * L ^ β ≤ (1 / 4 : ℝ) * L := by
          have h1 : (K : ℝ) * L ^ β ≤ (2 * (r_of T : ℝ) + 1) * (L ^ β + 1) + 1 := by
            dsimp only [K]; push_cast
            have : 0 ≤ (2 * (r_of T : ℝ) + 1) * 1 := by positivity
            linarith only [this]
          linarith only [h1, hmod, hL_pos]
        calc
          (d_J : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L) :=
            hprod_exp.trans (Real.exp_le_exp.mpr hK_exp)
          _ = (T : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.rpow_def_of_pos hT_pos, mul_comm]
      have htot_eq :
          (T : ℝ) / (d_J.totient : ℝ) = (T : ℝ) * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1)) := by
        rw [(prime_set_prod_dvd_iff_and_totient hP_prime hJP).2, div_eq_mul_one_div,
          Nat.cast_prod, one_div, Finset.prod_inv_distrib]
        congr 1
        refine prod_congr rfl fun ℓ hℓ => ?_
        rw [Nat.cast_sub (hP_prime ℓ (hJP hℓ)).one_lt.le, Nat.cast_one, one_div]
      rw [← htot_eq]
      exact hprog T ((le_max_left _ _).trans hT0) d_J hd1 hd_ub hcopT
    -- Card of retained subsets is at most `T^(1 / 200)`
    have hcard_J :
        (((P_T.powerset.filter (fun J => J.card ≤ K)).card : ℝ)) ≤
          (T : ℝ) ^ (1 / 200 : ℝ) := by
      have hP_card : (P_T.card : ℝ) ≤ Real.exp (L ^ β) := by
        have hsub : P_T ⊆ Icc 1 ⌊Real.exp (L ^ β)⌋₊ := fun ℓ hℓ => by
          have hI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hℓ).1).1
          exact mem_Icc.mpr ⟨by omega, hI.2⟩
        have hnat : P_T.card ≤ ⌊Real.exp (L ^ β)⌋₊ := by
          simpa [Nat.card_Icc] using card_le_card hsub
        exact (show (P_T.card : ℝ) ≤ (⌊Real.exp (L ^ β)⌋₊ : ℝ) by exact_mod_cast hnat).trans
          (Nat.floor_le (Real.exp_pos _).le)
      refine (card_powerset_le_le_exp (Real.rpow_nonneg hL_pos.le β) hP_card K).trans ?_
      have hexp_le : (K : ℝ) * (L ^ β + 1) + 1 ≤ (1 / 200 : ℝ) * L := by
        dsimp only [K]; push_cast; exact hmod
      calc
        Real.exp ((K : ℝ) * (L ^ β + 1) + 1)
          ≤ Real.exp ((1 / 200 : ℝ) * L) := Real.exp_le_exp.mpr hexp_le
        _ = (T : ℝ) ^ (1 / 200 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
    -- Compare Bonferroni progression sum with Bonferroni main term
    have hbonf_prog :
        |(∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card *
              ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                Real.log (p : ℝ)) -
          (T : ℝ) * ∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))| ≤
          C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3 := by
      rw [mul_sum, ← sum_sub_distrib]
      have hterm : ∀ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
          |(-1 : ℝ) ^ J.card *
              (∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                Real.log (p : ℝ)) -
            (T : ℝ) * ((-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1)))| ≤
            C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3 := by
        intro J hJ
        have hfac :
            (-1 : ℝ) ^ J.card *
                (∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                  Real.log (p : ℝ)) -
              (T : ℝ) * ((-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))) =
            (-1 : ℝ) ^ J.card *
              ((∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                  Real.log (p : ℝ)) -
                (T : ℝ) * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))) := by ring
        rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hJ_prog J hJ
      calc
        _ ≤ ∑ _J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
              (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3) :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
        _ = ((P_T.powerset.filter (fun J => J.card ≤ K)).card : ℝ) *
              (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (T : ℝ) ^ (1 / 200 : ℝ) * (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3) :=
            mul_le_mul_of_nonneg_right hcard_J (by positivity)
        _ = C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3 := by
            have hrp : (T : ℝ) ^ (1 / 200 : ℝ) * (T : ℝ) ^ (49 / 50 : ℝ) =
                (T : ℝ) ^ (197 / 200 : ℝ) := by
              rw [← Real.rpow_add hT_pos]; norm_num
            calc
              (T : ℝ) ^ (1 / 200 : ℝ) * (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3)
                = C * ((T : ℝ) ^ (1 / 200 : ℝ) * (T : ℝ) ^ (49 / 50 : ℝ)) * L ^ 3 := by ring
              _ = C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3 := by rw [hrp]
    -- Compare Bonferroni main term with `puncturedEulerDensity α β T`
    have hw_nn : ∀ ℓ ∈ P_T, 0 ≤ (1 : ℝ) / ((ℓ : ℝ) - 1) := by
      intro ℓ hℓ
      have hp := hP_prime ℓ hℓ
      have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
      positivity
    have hKW : 6 * (∑ ℓ ∈ P_T, (1 : ℝ) / ((ℓ : ℝ) - 1)) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith only [hW]
    have heuler_tail := abs_euler_sub_bonferroni_le_two_pow P_T
      (fun ℓ => (1 : ℝ) / ((ℓ : ℝ) - 1)) hw_nn K hKW
    have hpowK : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ (2 * r_of T) := by
      dsimp only [K]
      rw [pow_succ]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * r_of T) by positivity]
    have hV_lower_raw :
        (T : ℝ) * puncturedEulerDensity α β T -
            ((T : ℝ) * (1 / 2 : ℝ) ^ (2 * r_of T) +
              C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3) ≤
          markAvoidancePrimeMass α β T := by
      unfold puncturedEulerDensity
      have h1 := (abs_le.mp hbonf_prog).1
      have h2 := mul_le_mul_of_nonneg_left
        ((abs_le.mp (heuler_tail.trans hpowK)).2) hT_pos.le
      linarith only [hV_ge, h1, h2]
    -- Divide by `T * L^(α - β)` (`1 / L^(α - β) = L^(β - α)`)
    have hden_pos : 0 < (T : ℝ) * L ^ (α - β) :=
      mul_pos hT_pos (Real.rpow_pos_of_pos hL_pos _)
    rw [le_div_iff₀ hden_pos]
    refine le_trans ?_ hV_lower_raw
    have hL_cancel : L ^ (β - α) * L ^ (α - β) = 1 := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hL3_cancel : L ^ (3 + β - α) * L ^ (α - β) = L ^ 3 := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]
      congr 1; push_cast; ring
    have hT_cancel : (T : ℝ) ^ (-(3 / 200 : ℝ)) * (T : ℝ) = (T : ℝ) ^ (197 / 200 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos]; norm_num
    apply le_of_eq
    calc
      (puncturedEulerDensity α β T * L ^ (β - α) -
          ((1 / 2 : ℝ) ^ (2 * r_of T) * L ^ (β - α) +
            C * (T : ℝ) ^ (-(3 / 200 : ℝ)) * L ^ (3 + β - α))) *
          ((T : ℝ) * L ^ (α - β))
        = (T : ℝ) * puncturedEulerDensity α β T * (L ^ (β - α) * L ^ (α - β)) -
            ((T : ℝ) * (1 / 2 : ℝ) ^ (2 * r_of T) * (L ^ (β - α) * L ^ (α - β)) +
              C * ((T : ℝ) ^ (-(3 / 200 : ℝ)) * (T : ℝ)) *
                (L ^ (3 + β - α) * L ^ (α - β))) := by ring
      _ = (T : ℝ) * puncturedEulerDensity α β T -
            ((T : ℝ) * (1 / 2 : ℝ) ^ (2 * r_of T) +
              C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3) := by
          rw [hL_cancel, hL3_cancel, hT_cancel, mul_one, mul_one]
  · -- Upper Bonferroni inequality (`K = 2 * r_T`)
    filter_upwards [eventually_ge_atTop (max T₀ 16), hev_mod, hev_W,
      hexpα_atTop.eventually_ge_atTop 4, hlog_atTop.eventually_gt_atTop 2]
      with T hT0 hmod hW hexp4 hL2
    set P_T := subpowerPrimePool α β T
    set L := Real.log (T : ℝ)
    set K := 2 * r_of T
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hL_pos : 0 < L := by linarith only [hL2]
    have hP_prime : ∀ ℓ ∈ P_T, ℓ.Prime := fun ℓ hℓ =>
      (mem_filter.mp (mem_filter.mp hℓ).1).2.1
    have hP_not_dvd : ∀ ℓ ∈ P_T, ¬ ℓ ∣ T := fun ℓ hℓ => (mem_filter.mp hℓ).2
    have hV_le :
        markAvoidancePrimeMass α β T ≤
          ∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card *
              ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                Real.log (p : ℝ) := by
      unfold markAvoidancePrimeMass markAvoidancePrimes
      rw [sum_filter]
      have hpt : ∀ p ∈ (Ico 1 T).filter Nat.Prime,
          (if ∀ ℓ ∈ P_T, ¬ ℓ ∣ T - p then Real.log (p : ℝ) else 0) ≤
            (∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
              (-1 : ℝ) ^ J.card *
                (if (∏ ℓ ∈ J, ℓ) ∣ T - p then Real.log (p : ℝ) else 0)) := by
        intro p hp
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
        have hbonf := (bonferroni_finset_sandwich P_T (T - p) (r_of T)).2
        have hmul := mul_le_mul_of_nonneg_right hbonf hlogp_nn
        rw [sum_mul] at hmul
        refine (by split_ifs <;> simp : _ = _).le.trans (hmul.trans_eq ?_)
        refine sum_congr rfl fun J hJ => ?_
        have hdvd_eq :=
          (prime_set_prod_dvd_iff_and_totient hP_prime (mem_powerset.mp (mem_filter.mp hJ).1)).1
            (T - p)
        by_cases hall : ∀ ℓ ∈ J, ℓ ∣ T - p
        · rw [if_pos hall, if_pos (hdvd_eq.mpr hall)]; ring
        · rw [if_neg hall, if_neg (fun h => hall (hdvd_eq.mp h))]; ring
      refine (sum_le_sum hpt).trans_eq ?_
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [sum_filter, mul_sum]
    have hJ_prog : ∀ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
        |(∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
            Real.log (p : ℝ)) -
          (T : ℝ) * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))| ≤
          C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3 := by
      intro J hJ
      rcases mem_filter.mp hJ with ⟨hJP_mem, hJK⟩
      have hJP := mem_powerset.mp hJP_mem
      set d_J : ℕ := ∏ ℓ ∈ J, ℓ
      have hd1 : 1 ≤ d_J := Finset.prod_pos fun ℓ hℓ => (hP_prime ℓ (hJP hℓ)).pos
      have hcopT : Nat.Coprime T d_J :=
        Nat.Coprime.prod_right fun ℓ hℓ =>
          ((hP_prime ℓ (hJP hℓ)).coprime_iff_not_dvd.mpr (hP_not_dvd ℓ (hJP hℓ))).symm
      have hd_ub : (d_J : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := by
        have hprod_exp : (d_J : ℝ) ≤ Real.exp ((K : ℝ) * L ^ β) := by
          push_cast
          rw [Real.exp_nat_mul]
          refine (prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun ℓ hℓ => ?_).trans_eq
            (Finset.prod_const _)
          have hI := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hJP hℓ)).1).1).2
          exact (show (ℓ : ℝ) ≤ (⌊Real.exp (L ^ β)⌋₊ : ℝ) by exact_mod_cast hI).trans
            (Nat.floor_le (Real.exp_pos _).le)
        have hK_exp : (K : ℝ) * L ^ β ≤ (1 / 4 : ℝ) * L := by
          have h1 : (K : ℝ) * L ^ β ≤ (2 * (r_of T : ℝ) + 1) * (L ^ β + 1) + 1 := by
            dsimp only [K]; push_cast
            have hnn1 : 0 ≤ L ^ β := Real.rpow_nonneg hL_pos.le β
            have hnn2 : 0 ≤ 2 * (r_of T : ℝ) := by positivity
            nlinarith only [hnn1, hnn2]
          linarith only [h1, hmod, hL_pos]
        calc
          (d_J : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L) :=
            hprod_exp.trans (Real.exp_le_exp.mpr hK_exp)
          _ = (T : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
      have htot_eq :
          (T : ℝ) / (d_J.totient : ℝ) = (T : ℝ) * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1)) := by
        rw [(prime_set_prod_dvd_iff_and_totient hP_prime hJP).2, div_eq_mul_one_div,
          Nat.cast_prod, one_div, Finset.prod_inv_distrib]
        congr 1
        refine prod_congr rfl fun ℓ hℓ => ?_
        rw [Nat.cast_sub (hP_prime ℓ (hJP hℓ)).one_lt.le, Nat.cast_one, one_div]
      rw [← htot_eq]
      exact hprog T ((le_max_left _ _).trans hT0) d_J hd1 hd_ub hcopT
    have hcard_J :
        (((P_T.powerset.filter (fun J => J.card ≤ K)).card : ℝ)) ≤
          (T : ℝ) ^ (1 / 200 : ℝ) := by
      have hP_card : (P_T.card : ℝ) ≤ Real.exp (L ^ β) := by
        have hsub : P_T ⊆ Icc 1 ⌊Real.exp (L ^ β)⌋₊ := fun ℓ hℓ => by
          have hI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hℓ).1).1
          exact mem_Icc.mpr ⟨by omega, hI.2⟩
        have hnat : P_T.card ≤ ⌊Real.exp (L ^ β)⌋₊ := by
          simpa [Nat.card_Icc] using card_le_card hsub
        exact (show (P_T.card : ℝ) ≤ (⌊Real.exp (L ^ β)⌋₊ : ℝ) by exact_mod_cast hnat).trans
          (Nat.floor_le (Real.exp_pos _).le)
      refine (card_powerset_le_le_exp (Real.rpow_nonneg hL_pos.le β) hP_card K).trans ?_
      have hexp_le : (K : ℝ) * (L ^ β + 1) + 1 ≤ (1 / 200 : ℝ) * L := by
        have h1 : (K : ℝ) * (L ^ β + 1) + 1 ≤
            (2 * (r_of T : ℝ) + 1) * (L ^ β + 1) + 1 := by
          dsimp only [K]; push_cast
          have : 0 ≤ L ^ β + 1 := by positivity
          nlinarith only [this]
        exact h1.trans hmod
      calc
        Real.exp ((K : ℝ) * (L ^ β + 1) + 1)
          ≤ Real.exp ((1 / 200 : ℝ) * L) := Real.exp_le_exp.mpr hexp_le
        _ = (T : ℝ) ^ (1 / 200 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]
    have hbonf_prog :
        |(∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card *
              ∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                Real.log (p : ℝ)) -
          (T : ℝ) * ∑ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
            (-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))| ≤
          C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3 := by
      rw [mul_sum, ← sum_sub_distrib]
      have hterm : ∀ J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
          |(-1 : ℝ) ^ J.card *
              (∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                Real.log (p : ℝ)) -
            (T : ℝ) * ((-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1)))| ≤
            C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3 := by
        intro J hJ
        have hfac :
            (-1 : ℝ) ^ J.card *
                (∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                  Real.log (p : ℝ)) -
              (T : ℝ) * ((-1 : ℝ) ^ J.card * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))) =
            (-1 : ℝ) ^ J.card *
              ((∑ p ∈ ((Ico 1 T).filter Nat.Prime).filter (fun p => (∏ ℓ ∈ J, ℓ) ∣ T - p),
                  Real.log (p : ℝ)) -
                (T : ℝ) * ∏ ℓ ∈ J, (1 / ((ℓ : ℝ) - 1))) := by ring
        rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hJ_prog J hJ
      calc
        _ ≤ ∑ _J ∈ P_T.powerset.filter (fun J => J.card ≤ K),
              (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3) :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
        _ = ((P_T.powerset.filter (fun J => J.card ≤ K)).card : ℝ) *
              (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (T : ℝ) ^ (1 / 200 : ℝ) * (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3) :=
            mul_le_mul_of_nonneg_right hcard_J (by positivity)
        _ = C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3 := by
            have hrp : (T : ℝ) ^ (1 / 200 : ℝ) * (T : ℝ) ^ (49 / 50 : ℝ) =
                (T : ℝ) ^ (197 / 200 : ℝ) := by
              rw [← Real.rpow_add hT_pos]; norm_num
            calc
              (T : ℝ) ^ (1 / 200 : ℝ) * (C * (T : ℝ) ^ (49 / 50 : ℝ) * L ^ 3)
                = C * ((T : ℝ) ^ (1 / 200 : ℝ) * (T : ℝ) ^ (49 / 50 : ℝ)) * L ^ 3 := by ring
              _ = C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3 := by rw [hrp]
    have hw_nn : ∀ ℓ ∈ P_T, 0 ≤ (1 : ℝ) / ((ℓ : ℝ) - 1) := by
      intro ℓ hℓ
      have hp := hP_prime ℓ hℓ
      have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.two_le
      positivity
    have hKW : 6 * (∑ ℓ ∈ P_T, (1 : ℝ) / ((ℓ : ℝ) - 1)) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; exact hW
    have heuler_tail := abs_euler_sub_bonferroni_le_two_pow P_T
      (fun ℓ => (1 : ℝ) / ((ℓ : ℝ) - 1)) hw_nn K hKW
    have hV_upper_raw :
        markAvoidancePrimeMass α β T ≤
          (T : ℝ) * puncturedEulerDensity α β T +
            ((T : ℝ) * (1 / 2 : ℝ) ^ (2 * r_of T) +
              C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3) := by
      unfold puncturedEulerDensity
      have h1 := (abs_le.mp hbonf_prog).2
      have h2 := mul_le_mul_of_nonneg_left (abs_le.mp heuler_tail).1 hT_pos.le
      dsimp only [K] at h1 heuler_tail h2
      linarith only [hV_le, h1, h2]
    have hden_pos : 0 < (T : ℝ) * L ^ (α - β) :=
      mul_pos hT_pos (Real.rpow_pos_of_pos hL_pos _)
    rw [div_le_iff₀ hden_pos]
    refine hV_upper_raw.trans (le_of_eq ?_)
    have hL_cancel : L ^ (β - α) * L ^ (α - β) = 1 := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hL3_cancel : L ^ (3 + β - α) * L ^ (α - β) = L ^ 3 := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]
      congr 1; push_cast; ring
    have hT_cancel : (T : ℝ) ^ (-(3 / 200 : ℝ)) * (T : ℝ) = (T : ℝ) ^ (197 / 200 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos]; norm_num
    calc
      (T : ℝ) * puncturedEulerDensity α β T +
          ((T : ℝ) * (1 / 2 : ℝ) ^ (2 * r_of T) +
            C * (T : ℝ) ^ (197 / 200 : ℝ) * L ^ 3)
        = (T : ℝ) * puncturedEulerDensity α β T * (L ^ (β - α) * L ^ (α - β)) +
            ((T : ℝ) * (1 / 2 : ℝ) ^ (2 * r_of T) * (L ^ (β - α) * L ^ (α - β)) +
              C * ((T : ℝ) ^ (-(3 / 200 : ℝ)) * (T : ℝ)) *
                (L ^ (3 + β - α) * L ^ (α - β))) := by
          rw [hL_cancel, hL3_cancel, hT_cancel, mul_one, mul_one]
      _ = (puncturedEulerDensity α β T * L ^ (β - α) +
            ((1 / 2 : ℝ) ^ (2 * r_of T) * L ^ (β - α) +
              C * (T : ℝ) ^ (-(3 / 200 : ℝ)) * L ^ (3 + β - α))) *
          ((T : ℝ) * L ^ (α - β)) := by ring

/-- **Goldbach-Scale Norm-Removal Barrier for Subpower Auxiliary Marks:**
for every `0 < α < β < 1` and every `K > 0`, eventually for all `T`, every function
`M : ℕ → ℂ` vanishing on integers avoiding `subpowerPrimePool α β T` satisfies
`∑_{1 ≤ p < T, p prime} (log p) ‖1 - M(T - p)‖² ≥ V_{α, β}(T) > K * T / log T`. -/
theorem eventually_markAvoidance_l2_exceeds_goldbach_scale {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1) (K : ℝ) :
    ∀ᶠ T : ℕ in atTop,
      K * ((T : ℝ) / Real.log (T : ℝ)) < markAvoidancePrimeMass α β T ∧
      ∀ M : ℕ → ℂ,
        (∀ n : ℕ, (∀ ℓ ∈ subpowerPrimePool α β T, ¬ ℓ ∣ n) → M n = 0) →
        K * ((T : ℝ) / Real.log (T : ℝ)) <
          ∑ p ∈ (Ico 1 T).filter Nat.Prime, Real.log (p : ℝ) * ‖1 - M (T - p)‖ ^ 2 := by
  have hV := (tendsto_markAvoidancePrimeMass_div hα0 hαβ hβ1).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hlog_top : Tendsto (fun T : ℕ => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap_pos : 0 < 1 - (β - α) := by linarith only [hα0, hβ1]
  have hgrow := ((tendsto_rpow_atTop hgap_pos).comp hlog_top).eventually_gt_atTop (2 * max K 0)
  filter_upwards [hV, hgrow, hlog_top.eventually_gt_atTop 1, eventually_ge_atTop 3]
    with T hV_half hK_lt hL1 hT3
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hL_pos : 0 < Real.log (T : ℝ) := by linarith only [hL1]
  have hden_pos : 0 < (T : ℝ) * Real.log (T : ℝ) ^ (α - β) :=
    mul_pos hT_pos (Real.rpow_pos_of_pos hL_pos _)
  have hV_gt : (1 / 2 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) ^ (α - β)) <
      markAvoidancePrimeMass α β T := (lt_div_iff₀ hden_pos).mp hV_half
  have hK_scale :
      K * ((T : ℝ) / Real.log (T : ℝ)) <
        (1 / 2 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) ^ (α - β)) := by
    dsimp only [Function.comp_apply] at hK_lt
    have hK_le_max : K ≤ max K 0 := le_max_left K 0
    have h1 : 2 * K < Real.log (T : ℝ) ^ (1 - (β - α)) := by linarith only [hK_le_max, hK_lt]
    have h2 : K / Real.log (T : ℝ) < (1 / 2 : ℝ) * Real.log (T : ℝ) ^ (α - β) := by
      rw [div_lt_iff₀ hL_pos]
      have hrp : Real.log (T : ℝ) ^ (α - β) * Real.log (T : ℝ) =
          Real.log (T : ℝ) ^ (1 - (β - α)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (Real.log (T : ℝ))]
        rw [← Real.rpow_add hL_pos]
        congr 1; ring
      linarith only [h1, hrp]
    have hm := mul_lt_mul_of_pos_right h2 hT_pos
    linarith only [hm, show K * ((T : ℝ) / Real.log (T : ℝ)) =
      (K / Real.log (T : ℝ)) * (T : ℝ) by ring,
      show (1 / 2 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) ^ (α - β)) =
      ((1 / 2 : ℝ) * Real.log (T : ℝ) ^ (α - β)) * (T : ℝ) by ring]
  have hstrict : K * ((T : ℝ) / Real.log (T : ℝ)) < markAvoidancePrimeMass α β T :=
    lt_trans hK_scale hV_gt
  refine ⟨hstrict, fun M hM => lt_of_lt_of_le hstrict ?_⟩
  exact mark_avoidance_l2_lower_bound ((Ico 1 T).filter Nat.Prime)
    (fun p => Real.log (p : ℝ))
    (fun p hp => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
    (fun p => ∀ ℓ ∈ subpowerPrimePool α β T, ¬ ℓ ∣ T - p)
    (fun p => M (T - p))
    (fun p hp => hM (T - p) (mem_filter.mp hp).2)

end

end GaloisForLFunctions.Goldbach.Parity

#print axioms GaloisForLFunctions.Goldbach.Parity.mark_avoidance_orthogonal_l2_decomposition
#print axioms GaloisForLFunctions.Goldbach.Parity.mark_avoidance_l2_lower_bound
#print axioms GaloisForLFunctions.Goldbach.Parity.mark_avoidance_l1_lower_bound
#print axioms GaloisForLFunctions.Goldbach.Parity.uniformReciprocalMark_eq_indicator
#print axioms GaloisForLFunctions.Goldbach.Parity.uniformReciprocalMark_attains_l2_minimum
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_abs_primeLog_progression_sub_le_power_saving
#print axioms GaloisForLFunctions.Goldbach.Parity.tendsto_puncturedEulerDensity_mul_rpow_log
#print axioms GaloisForLFunctions.Goldbach.Parity.tendsto_markAvoidancePrimeMass_div
#print axioms GaloisForLFunctions.Goldbach.Parity.eventually_markAvoidance_l2_exceeds_goldbach_scale

