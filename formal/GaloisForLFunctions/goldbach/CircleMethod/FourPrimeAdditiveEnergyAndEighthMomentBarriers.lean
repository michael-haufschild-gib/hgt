import GaloisForLFunctions.goldbach.CircleMethod.EvenSubgridAndMinorArcMomentBarriers

/-!
# Exact Half-Grid Four-Prime Additive Energy, `L^∞`-Independent Fourth-Moment Bessel Floor, and Eighth-Moment Phase Barriers

Building on the even-subgrid antipodal folding and dual eighth-moment cyclic convolution law of
`EvenSubgridAndMinorArcMomentBarriers`, this module establishes the exact four-prime additive energy
identity on `ℤ / R' ℤ` (`R = 2 R'`) and proves two sharp phase/moment barriers alongside the
`s = 0` conjugation saving:

1. **Exact half-grid four-prime additive energy and representable-target Cauchy–Schwarz lower bound
   (`dyadicPrimeGridSum_sq_eq_even_goldbach_dft`,
   `sum_norm_pow_four_dyadicPrimeGridSum_halfGrid`,
   `even_goldbach_representable_card_mul_fourth_moment_ge`):**
   Whenever `2 ≤ N` and `2 * N < R'`,
   `dyadicPrimeGridSum (2 * R') N r ^ 2 = ∑_{K < R'} G_N(2 K) e(K r / R')`,
   `(1 / R') ∑_{r < R'} ‖dyadicPrimeGridSum (2 * R') N r‖⁴ = ∑_{K < R'} G_N(2 K)²`,
   and `(∑_{N < p ≤ 2 N} log p)⁴ ≤ #{K < R' : 0 < G_N(2 K)} · ((1 / R') ∑_{r < R'} ‖S_{2 R', N}(r)‖⁴)`.

2. **`L^∞`-independent Cauchy–Schwarz floor on the fourth-moment minor-arc Bessel bound
   (`fourth_moment_minorArc_bessel_floor`):**
   Whenever `2 ≤ N`, `N < R'`, and `2 |filter P| (∑ log p)² ≤ R' ∑ (log p)²`,
   `(1 / 4) (∑_{N < p ≤ 2 N} (log p)²)² ≤ (1 / R') ∑_{r < R', ¬ P r} ‖S_{2 R', N}(r)‖⁴`.
   Thus `(1 / (Δ² R')) ∑_{r < R', ¬ P r} ‖S(r)‖⁴` grows as `Ω((log N)²)` at `Δ = c N` even under
   optimal square-root minor-arc `L^∞` cancellation, ruling out `#E < 1` via fourth-moment Bessel.

3. **Unphased eighth-moment convolution blowup vs. phase-retained `s = 0` slice saving
   (`unphased_eighth_moment_convolution_floor`, `zero_shift_eighth_moment_slice_le`):**
   Replacing `f(r) = 1_{¬ P r} S_{2 R', N}(r)²` by `g(r) = 1_{¬ P r} ‖S_{2 R', N}(r)‖²` inside
   `(1 / (R')³) ∑_{s < R'} ‖(f * f)(s)‖²` blows the bound up to `≥ (1 / 16) (∑ (log p)²)⁴ ≫ Δ⁴` via
   the `K = 0` Fourier mode of `g`, whereas with phase retained the `s = 0` conjugation slice is at
   most `(B⁴ / R') (∑ (log p)²)²` (`≪ Δ⁴` whenever `B ≪ N^(3/4 - ε)` and `R' ≍ N`), isolating
   off-zero-slice (`1 ≤ s < R'`) phase cancellation in `f * f` as the exact single-target frontier.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Elementary Finite Cauchy–Schwarz and Minor-Arc `L²` Lower Floor -/

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ a ∈ S, f a) ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ S, f a ^ 2 := by
  have hnn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ 2) =
        2 * ((S.card : ℝ) * (∑ a ∈ S, f a ^ 2) - (∑ a ∈ S, f a) ^ 2) := by
    have hpt : ∀ a b : α, (f a - f b) ^ 2 = (f a ^ 2 + f b ^ 2) - 2 * (f a * f b) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a ∈ S, ∑ _b ∈ S, f a ^ 2) = (S.card : ℝ) * ∑ a ∈ S, f a ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have h2 : (∑ _a ∈ S, ∑ b ∈ S, f b ^ 2) = (S.card : ℝ) * ∑ b ∈ S, f b ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ a ∈ S, ∑ b ∈ S, 2 * (f a * f b)) = 2 * (∑ a ∈ S, f a) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.mul_sum, sq, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum S f (f a)).symm
    rw [h1, h2, h3]
    ring
  linarith only [hnn, hexp]

private lemma halfGrid_minorArc_l2_lower_bound {R' N : ℕ}
    (hN : 2 ≤ N) (hNR' : N < R') (P : ℕ → Prop) [DecidablePred P]
    (hmeas : 2 * (((range R').filter P).card : ℝ) *
        (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 ≤
      (R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) :
    (1 / 2 : ℝ) * ((R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) ≤
      ∑ r ∈ (range R').filter (fun r : ℕ => ¬ P r),
        ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
  have hpars := sum_norm_sq_dyadicPrimeGridSum_halfGrid hN hNR'
  rw [← Finset.sum_filter_add_sum_filter_not (range R') P] at hpars
  have hsup_P : ∀ r : ℕ,
      ‖dyadicPrimeGridSum (2 * R') N r‖ ≤
        ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀ := by
    intro r
    unfold dyadicPrimeGridSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₀ hp₀ => ?_)
    have hpp : p₀.Prime := (mem_filter.mp hp₀).2
    have hlog : 0 ≤ Real.log p₀ := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg hlog]
  have hmaj_le :
      ∑ r ∈ (range R').filter P, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 ≤
        (((range R').filter P).card : ℝ) *
          (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 := by
    calc
      ∑ r ∈ (range R').filter P, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2
        ≤ ∑ _r ∈ (range R').filter P,
            (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 :=
          Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) (hsup_P r) 2
      _ = (((range R').filter P).card : ℝ) *
            (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  linarith only [hpars, hmaj_le, hmeas]

/-! ## §2. Exact Half-Grid Four-Prime Additive Energy Identity & Representable-Target Lower Bound -/

/-- **Exact even-target DFT expansion of `dyadicPrimeGridSum (2 * R') N r ^ 2`:**
whenever `2 ≤ N` and `2 * N < R'`, every pair of primes `p₁, p₂ ∈ (N, 2 N]` is odd with
`p₁ + p₂ = 2 K < 2 R'`, yielding
`S_{2 R', N}(r)² = ∑_{K < R'} (dyadicGoldbachWeight N (2 * K)) e(K r / R')`. -/
theorem dyadicPrimeGridSum_sq_eq_even_goldbach_dft {R' N : ℕ}
    (hN : 2 ≤ N) (h2N : 2 * N < R') (r : ℕ) :
    dyadicPrimeGridSum (2 * R') N r ^ 2 =
      ∑ K ∈ range R', (dyadicGoldbachWeight N (2 * K) : ℂ) * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ)) := by
  have hR'0 : 0 < R' := by omega
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  set P_pr := (Ioc N (2 * N)).filter Nat.Prime
  have hodd_pr : ∀ p ∈ P_pr, p % 2 = 1 := by
    intro p hp
    obtain ⟨hI, hpp⟩ := mem_filter.mp hp
    have hgt2 : 2 < p := lt_of_le_of_lt hN (mem_Ioc.mp hI).1
    by_contra hmod
    have h2dvd : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases (Nat.dvd_prime hpp).mp h2dvd with h1 | rfl <;> omega
  -- Rewrite the RHS by unfolding `dyadicGoldbachWeight` and commuting the `K` sum inward.
  symm
  calc
    ∑ K ∈ range R', (dyadicGoldbachWeight N (2 * K) : ℂ) * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ))
      = ∑ K ∈ range R',
          ∑ p₁ ∈ P_pr,
            ∑ p₂ ∈ P_pr,
              if p₁ + p₂ = 2 * K then
                ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ))
              else 0 := by
        refine Finset.sum_congr rfl fun K _ => ?_
        unfold dyadicGoldbachWeight
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        split_ifs <;> simp
    _ = ∑ p₁ ∈ P_pr,
          ∑ p₂ ∈ P_pr,
            ∑ K ∈ range R',
              if p₁ + p₂ = 2 * K then
                ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ))
              else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
    _ = ∑ p₁ ∈ P_pr,
          ∑ p₂ ∈ P_pr,
            ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
              ex ((((p₁ + p₂ : ℕ) : ℝ) * (r : ℝ)) / (((2 * R' : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => ?_
        have hm1 : p₁ % 2 = 1 := hodd_pr p₁ hp₁
        have hm2 : p₂ % 2 = 1 := hodd_pr p₂ hp₂
        have hp1_hi : p₁ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
        have hp2_hi : p₂ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₂).1).2
        let K₀ : ℕ := (p₁ + p₂) / 2
        have h2K₀ : 2 * K₀ = p₁ + p₂ := by dsimp only [K₀]; omega
        have hK₀_lt : K₀ < R' := by dsimp only [K₀]; omega
        have hiff : ∀ K : ℕ, (p₁ + p₂ = 2 * K) ↔ (K = K₀) := fun K => by omega
        have hsumK :
            (∑ K ∈ range R',
                if p₁ + p₂ = 2 * K then
                  ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ))
                else 0) =
              ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) * ex ((K₀ : ℝ) * (r : ℝ) / (R' : ℝ)) := by
          have hcongr :
              (∑ K ∈ range R',
                  if p₁ + p₂ = 2 * K then
                    ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ))
                  else 0) =
                ∑ K ∈ range R',
                  if K = K₀ then
                    ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ))
                  else 0 :=
            Finset.sum_congr rfl fun K _ => by
              by_cases hK : K = K₀
              · rw [if_pos ((hiff K).mpr hK), if_pos hK]
              · rw [if_neg (fun h => hK ((hiff K).mp h)), if_neg hK]
          rw [hcongr, Finset.sum_ite_eq' (range R') K₀, if_pos (mem_range.mpr hK₀_lt)]
        rw [hsumK]
        congr 2
        have h2K₀_r : ((p₁ + p₂ : ℕ) : ℝ) = 2 * (K₀ : ℝ) := by exact_mod_cast h2K₀.symm
        rw [h2K₀_r]
        push_cast
        field_simp [hR'r.ne']
        ring
    _ = dyadicPrimeGridSum (2 * R') N r ^ 2 := by
        unfold dyadicPrimeGridSum
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Complex.ofReal_mul]
        have hex_mul :
            ex ((p₁ : ℝ) * (r : ℝ) / (((2 * R' : ℕ) : ℝ))) *
                ex ((p₂ : ℝ) * (r : ℝ) / (((2 * R' : ℕ) : ℝ))) =
              ex ((((p₁ + p₂ : ℕ) : ℝ) * (r : ℝ)) / (((2 * R' : ℕ) : ℝ))) := by
          rw [← ex_add]
          congr 1
          push_cast
          ring
        calc
          ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)) *
              ex ((((p₁ + p₂ : ℕ) : ℝ) * (r : ℝ)) / (((2 * R' : ℕ) : ℝ)))
            = ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)) *
                (ex ((p₁ : ℝ) * (r : ℝ) / (((2 * R' : ℕ) : ℝ))) *
                  ex ((p₂ : ℝ) * (r : ℝ) / (((2 * R' : ℕ) : ℝ)))) := by rw [hex_mul]
          _ = ((Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * (r : ℝ) / (((2 * R' : ℕ) : ℝ)))) *
                ((Real.log p₂ : ℂ) * ex ((p₂ : ℝ) * (r : ℝ) / (((2 * R' : ℕ) : ℝ)))) := by ring

/-- **Exact half-grid four-prime additive energy identity:**
for every `2 ≤ N` and `2 * N < R'`,
`(1 / R') ∑_{r < R'} ‖dyadicPrimeGridSum (2 * R') N r‖⁴ = ∑_{K < R'} (dyadicGoldbachWeight N (2 * K))²`. -/
theorem sum_norm_pow_four_dyadicPrimeGridSum_halfGrid {R' N : ℕ}
    (hN : 2 ≤ N) (h2N : 2 * N < R') :
    (1 / (R' : ℝ)) * ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 =
      ∑ K ∈ range R', (dyadicGoldbachWeight N (2 * K)) ^ 2 := by
  have hR'0 : 0 < R' := by omega
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  set c : ℕ → ℂ := fun K => (dyadicGoldbachWeight N (2 * K) : ℂ)
  have hlhs :
      ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 =
        ∑ r ∈ range R', Complex.normSq (∑ K ∈ range R', c K * ex ((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← dyadicPrimeGridSum_sq_eq_even_goldbach_dft hN h2N r,
      Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
  have hpars := sum_normSq_eq hR'0 le_rfl c
  have hrhs :
      ∑ K ∈ range R', Complex.normSq (c K) =
        ∑ K ∈ range R', (dyadicGoldbachWeight N (2 * K)) ^ 2 :=
    Finset.sum_congr rfl fun K _ => by dsimp only [c]; rw [Complex.normSq_ofReal, sq]
  rw [hlhs, hpars, hrhs, one_div, inv_mul_cancel_left₀ hR'r.ne']

/-- **Representable-target Cauchy–Schwarz lower bound from the half-grid fourth moment:**
for every `2 ≤ N` and `2 * N < R'`,
`(∑_{N < p ≤ 2 N} log p)⁴ ≤ #{K < R' : 0 < dyadicGoldbachWeight N (2 * K)} · ((1 / R') ∑_{r < R'} ‖S_{2 R', N}(r)‖⁴)`. -/
theorem even_goldbach_representable_card_mul_fourth_moment_ge {R' N : ℕ}
    (hN : 2 ≤ N) (h2N : 2 * N < R') :
    (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 4 ≤
      (((range R').filter (fun K => 0 < dyadicGoldbachWeight N (2 * K))).card : ℝ) *
        ((1 / (R' : ℝ)) * ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4) := by
  -- Evaluate `dyadicPrimeGridSum_sq_eq_even_goldbach_dft` at `r = 0` to sum `G_N(2 K)`.
  have h0 := dyadicPrimeGridSum_sq_eq_even_goldbach_dft hN h2N 0
  have hl0 :
      dyadicPrimeGridSum (2 * R') N 0 =
        ((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p : ℝ) : ℂ) := by
    unfold dyadicPrimeGridSum
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [ex_zero]
  have hr0 :
      (∑ K ∈ range R', (dyadicGoldbachWeight N (2 * K) : ℂ) * ex ((K : ℝ) * (0 : ℝ) / (R' : ℝ))) =
        ((∑ K ∈ range R', dyadicGoldbachWeight N (2 * K) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp [ex_zero]
  rw [hl0, hr0, ← Complex.ofReal_pow] at h0
  have hsum_G :
      (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 =
        ∑ K ∈ range R', dyadicGoldbachWeight N (2 * K) :=
    Complex.ofReal_inj.mp h0
  have hG_nn : ∀ M : ℕ, 0 ≤ dyadicGoldbachWeight N M := by
    intro M
    unfold dyadicGoldbachWeight
    refine Finset.sum_nonneg fun p₁ hp₁ => Finset.sum_nonneg fun p₂ hp₂ => ?_
    have h1 : p₁.Prime := (mem_filter.mp hp₁).2
    have h2 : p₂.Prime := (mem_filter.mp (mem_filter.mp hp₂).1).2
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h1.one_lt.le))
      (Real.log_nonneg (by exact_mod_cast h2.one_lt.le))
  set S_pos := (range R').filter (fun K => 0 < dyadicGoldbachWeight N (2 * K))
  have hsupp_sum :
      ∑ K ∈ range R', dyadicGoldbachWeight N (2 * K) =
        ∑ K ∈ S_pos, dyadicGoldbachWeight N (2 * K) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range R')
      (fun K => 0 < dyadicGoldbachWeight N (2 * K))]
    have hzero :
        ∑ K ∈ (range R').filter (fun K => ¬ 0 < dyadicGoldbachWeight N (2 * K)),
          dyadicGoldbachWeight N (2 * K) = 0 := by
      refine Finset.sum_eq_zero fun K hK => ?_
      have hnot : ¬ 0 < dyadicGoldbachWeight N (2 * K) := (mem_filter.mp hK).2
      linarith only [hG_nn (2 * K), not_lt.mp hnot]
    rw [hzero, add_zero]
  have hcs := sq_sum_le_card_mul_sum_sq_real S_pos (fun K => dyadicGoldbachWeight N (2 * K))
  have hsub_sq :
      ∑ K ∈ S_pos, (dyadicGoldbachWeight N (2 * K)) ^ 2 ≤
        ∑ K ∈ range R', (dyadicGoldbachWeight N (2 * K)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  rw [sum_norm_pow_four_dyadicPrimeGridSum_halfGrid hN h2N]
  calc
    (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 4
      = ((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2) ^ 2 := by ring
    _ = (∑ K ∈ S_pos, dyadicGoldbachWeight N (2 * K)) ^ 2 := by rw [hsum_G, hsupp_sum]
    _ ≤ (S_pos.card : ℝ) * ∑ K ∈ S_pos, (dyadicGoldbachWeight N (2 * K)) ^ 2 := hcs
    _ ≤ (S_pos.card : ℝ) * ∑ K ∈ range R', (dyadicGoldbachWeight N (2 * K)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub_sq (Nat.cast_nonneg _)

/-! ## §3. `L^∞`-Independent Fourth-Moment Bessel Floor & Eighth-Moment Phase Barriers -/

/-- **`L^∞`-independent Cauchy–Schwarz floor on the fourth-moment minor-arc Bessel RHS:**
whenever `2 ≤ N`, `N < R'`, and `P` has sub-threshold measure on `range R'`,
`(1 / 4) (∑_{N < p ≤ 2 N} (log p)²)² ≤ (1 / R') ∑_{r < R', ¬ P r} ‖S_{2 R', N}(r)‖⁴`,
ruling out `#E < 1` via fourth-moment Bessel at `Δ = c N` even under optimal square-root `L^∞`
minor-arc cancellation. -/
theorem fourth_moment_minorArc_bessel_floor {R' N : ℕ}
    (hN : 2 ≤ N) (hNR' : N < R') (P : ℕ → Prop) [DecidablePred P]
    (hmeas : 2 * (((range R').filter P).card : ℝ) *
        (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 ≤
      (R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) :
    (1 / 4 : ℝ) * (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) ^ 2 ≤
      (1 / (R' : ℝ)) * ∑ r ∈ (range R').filter (fun r : ℕ => ¬ P r),
        ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
  have hR'0 : 0 < R' := by omega
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  set S_Q := (range R').filter (fun r : ℕ => ¬ P r)
  have hl2 := halfGrid_minorArc_l2_lower_bound hN hNR' P hmeas
  have hcs := sq_sum_le_card_mul_sum_sq_real S_Q
    (fun r => ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2)
  have hcard_le : (S_Q.card : ℝ) ≤ (R' : ℝ) := by
    have hc : S_Q.card ≤ R' :=
      (Finset.card_le_card (filter_subset _ (range R'))).trans (by rw [card_range])
    exact_mod_cast hc
  have hpow4 :
      ∑ r ∈ S_Q, (‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2) ^ 2 =
        ∑ r ∈ S_Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hpow4] at hcs
  have hsq_lo :
      ((1 / 2 : ℝ) * ((R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2)) ^ 2 ≤
        (R' : ℝ) * ∑ r ∈ S_Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
    have hnn :
        0 ≤ (1 / 2 : ℝ) * ((R' : ℝ) *
          ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg hR'r.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact (pow_le_pow_left₀ hnn hl2 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right hcard_le
        (Finset.sum_nonneg fun _ _ => by positivity)))
  have hdiv := mul_le_mul_of_nonneg_left hsq_lo (by positivity : 0 ≤ 1 / ((R' : ℝ) ^ 2))
  refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
  · field_simp [hR'r.ne']; ring
  · field_simp [hR'r.ne']

/-- **Zero-mode blowup of the unphased dual eighth-moment cyclic convolution:**
if `f(r) = 1_{¬ P r} S_{2 R', N}(r)²` is replaced by `g(r) = 1_{¬ P r} ‖S_{2 R', N}(r)‖²` inside
the dual eighth-moment convolution `(1 / (R')³) ∑_{s < R'} ((g * g)(s))²`, the `K = 0` Fourier mode
forces a lower bound `≥ (1 / 16) (∑_{N < p ≤ 2 N} (log p)²)⁴ ≍ N⁴ (log N)⁴ ≫ Δ⁴`. -/
theorem unphased_eighth_moment_convolution_floor {R' N : ℕ}
    (hN : 2 ≤ N) (hNR' : N < R') (P : ℕ → Prop) [DecidablePred P]
    (hmeas : 2 * (((range R').filter P).card : ℝ) *
        (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p₀) ^ 2 ≤
      (R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) :
    let g : ℕ → ℝ := fun r => if ¬ P r then ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 else 0
    (1 / 16 : ℝ) * (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) ^ 4 ≤
      (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ range R',
          (∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            g ab.1 * g ab.2) ^ 2 := by
  intro g
  have hR'0 : 0 < R' := by omega
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  have hl2 := halfGrid_minorArc_l2_lower_bound hN hNR' P hmeas
  have hduality := sum_norm_pow_four_halfGrid_fourier_eq hR'0 (fun r => (g r : ℂ))
  have hrhs_eq :
      (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ range R',
          ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            (g ab.1 : ℂ) * (g ab.2 : ℂ)‖ ^ 2 =
      (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ range R',
          (∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            g ab.1 * g ab.2) ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcast :
        (∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            (g ab.1 : ℂ) * (g ab.2 : ℂ)) =
          ((∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            g ab.1 * g ab.2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hrhs_eq, ← hduality]
  have h0_mem : 0 ∈ range R' := mem_range.mpr hR'0
  have hsingle :
      ‖(1 / (R' : ℂ)) * ∑ r ∈ range R', (g r : ℂ) * ex (-((0 : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 4 ≤
        ∑ K ∈ range R',
          ‖(1 / (R' : ℂ)) * ∑ r ∈ range R', (g r : ℂ) * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))‖ ^ 4 :=
    Finset.single_le_sum (fun _ _ => by positivity) h0_mem
  refine le_trans ?_ hsingle
  have hg_nn : ∀ r : ℕ, 0 ≤ g r := fun r => by
    dsimp only [g]; split_ifs <;> positivity
  have h0_eval :
      ‖(1 / (R' : ℂ)) * ∑ r ∈ range R', (g r : ℂ) * ex (-((0 : ℝ) * (r : ℝ) / (R' : ℝ)))‖ =
        (1 / (R' : ℝ)) * ∑ r ∈ (range R').filter (fun r : ℕ => ¬ P r),
          ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
    have hsum_c :
        (1 / (R' : ℂ)) * (∑ r ∈ range R', (g r : ℂ) * ex (-((0 : ℝ) * (r : ℝ) / (R' : ℝ)))) =
          (((1 / (R' : ℝ)) * ∑ r ∈ range R', g r : ℝ) : ℂ) := by
      have hex0 : ∀ r : ℕ, (g r : ℂ) * ex (-((0 : ℝ) * (r : ℝ) / (R' : ℝ))) = (g r : ℂ) :=
        fun r => by simp [ex_zero]
      simp_rw [hex0]
      push_cast
      rfl
    rw [hsum_c, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => hg_nn r))]
    congr 1
    rw [Finset.sum_filter]
  rw [h0_eval]
  have hbase_ge :
      (1 / 2 : ℝ) * (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) ≤
        (1 / (R' : ℝ)) * ∑ r ∈ (range R').filter (fun r : ℕ => ¬ P r),
          ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 1 / (R' : ℝ))
    refine le_trans (le_of_eq ?_) hm
    field_simp [hR'r.ne']
  have hnn : 0 ≤ (1 / 2 : ℝ) * (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_of_eq (by ring)).trans (pow_le_pow_left₀ hnn hbase_ge 4)

/-- **Sub-`Δ⁴` saving of the phase-retained `s = 0` eighth-moment conjugation slice:**
whenever `2 ≤ N`, `N < R'`, and `‖dyadicPrimeGridSum (2 * R') N r‖ ≤ B` (`B ≥ 0`) across
`(range R').filter Q`, the `s = 0` conjugation slice of the phase-retained dual eighth moment
satisfies `(1 / (R')³) (∑_{r < R', Q r} ‖S_{2 R', N}(r)‖⁴)² ≤ (B⁴ / R') (∑_{N < p ≤ 2 N} (log p)²)²`. -/
theorem zero_shift_eighth_moment_slice_le {R' N : ℕ}
    (hN : 2 ≤ N) (hNR' : N < R') (Q : ℕ → Prop) [DecidablePred Q]
    {B : ℝ} (_hB : 0 ≤ B)
    (hsup : ∀ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ≤ B) :
    (1 / ((R' : ℝ) ^ 3)) *
        (∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4) ^ 2 ≤
      (B ^ 4 / (R' : ℝ)) *
        (∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) ^ 2 := by
  have hR'0 : 0 < R' := by omega
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  have hsum4 :
      ∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 ≤
        B ^ 2 * ((R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) := by
    calc
      ∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4
        ≤ ∑ r ∈ (range R').filter Q,
            B ^ 2 * ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr2 : ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hsup r hr) 2
          calc
            ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4
              = ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 *
                  ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by ring
            _ ≤ B ^ 2 * ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
      _ ≤ ∑ r ∈ range R', B ^ 2 * ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset Q (range R'))
            fun _ _ _ => mul_nonneg (sq_nonneg B) (sq_nonneg _)
      _ = B ^ 2 * ∑ r ∈ range R', ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = B ^ 2 * ((R' : ℝ) * ∑ p₀ ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p₀) ^ 2) := by
          rw [sum_norm_sq_dyadicPrimeGridSum_halfGrid hN hNR']
  have hsq := pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => by positivity) hsum4 2
  have hdiv := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / ((R' : ℝ) ^ 3))
  refine hdiv.trans_eq ?_
  field_simp [hR'r.ne']
  ring

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.dyadicPrimeGridSum_sq_eq_even_goldbach_dft
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_pow_four_dyadicPrimeGridSum_halfGrid
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.even_goldbach_representable_card_mul_fourth_moment_ge
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.fourth_moment_minorArc_bessel_floor
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.unphased_eighth_moment_convolution_floor
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.zero_shift_eighth_moment_slice_le
