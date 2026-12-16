import GaloisForLFunctions.goldbach.CircleMethod.FejerReflectionDualityAndSubparitySieveBridge
import GaloisForLFunctions.RHTower.Sieve.MertensSecond

/-!
# Asymmetric Bilinear Torsion-Fejér Reflection Duality, Primorial Type-I Periodic and Goldbach Densities, and the Sharp `D^(1 / e)` Mertens Shell Threshold

Can the off-target `2×` parity barrier of the disjoint torsion-Fejér circle method on `ℤ/(Q₀ R')ℤ`
(`M - 1 ≤ Q₀ R'`, `2 L ≤ R'`) be bypassed by making the torsion-Fejér functional asymmetric in its
two arithmetic weights — pairing a prime weight `u` against either a linear combination
`v_{α, β} = α (P - S) + β (P + S)` of the cubic-rough Buchstab minorant `P - S` and Möbius-dilation
majorant `P + S`, or a primorial-filtered Type-I linear prime-divisor minorant
`W_{Q₀, S}(n) = 1_{gcd(n, Q₀) = 1} (1 - ∑_{p ∈ S, p ∣ n} 1)` with `Q₀ ∣ ∏_{p ≤ z₀} p`?

This module establishes the exact bilinear reflection and rank-`2` co-linearity laws, the exact
single-period and Goldbach-pair densities of `W_{Q₀, S}`, and the sharp `O(1 / log z₀)` Mertens
shell sandwich locating the sub-cubic Type-I positivity transition at `z₀ = D^(1 / e)`:

1. **Asymmetric bilinear torsion-Fejér congruence expansion, exact realness, `L ↔ R' - L` reflection
   duality, and rank-`2` Buchstab–dilation co-linearity
   (`fejerBilinearTorsionMajorArc_diag_eq`,
   `fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum`,
   `im_fejerBilinearTorsionMajorArc_eq_zero`,
   `fejerBilinearTorsionMajorArc_reflect_duality_eq`,
   `fejerBilinearTorsionMajorArc_full_bandwidth_eq`,
   `bilinear_fejer_buchstab_dilation_colinearity_collapse`,
   `bilinear_fejer_buchstab_offTarget_sign_reversal`,
   `dilation_majorant_sub_offTarget_implies_goldbach_pos`):**
   - For arbitrary real weights `u, v : ℕ → ℝ`, `fejerBilinearTorsionMajorArc Q₀ R' L M u v` is
     purely real and equals `bilinearTargetGoldbach M u v + congruentFejerBilinearOffTarget Q₀ R' L M u v`,
     satisfies `L² ℱ(L) - (R' - L)² ℱ(R' - L) = R' (2 L - R') G(u, v; M)` when `M - 1 ≤ Q₀ R'`,
     and recovers `G(u, v; M)` identically at `L = R'`.
   - Across `v_{α, β} = α (P - S) + β (P + S)`, cancelling the off-target prime-pair remainder
     coefficient (`α + β = 0`) simultaneously annihilates `(α + β) G(u, P; M) = 0`; pure Buchstab
     `(1, 0)` retains the full off-target prime-pair subtraction while reducing the major-arc value
     when `u, S ≥ 0`, whereas the dilation majorant `(0, 1)` certifies `G(u, P; M) > 0` whenever its
     major-arc transform exceeds its off-target remainder plus `G(u, S; M)`.

2. **Exact single-period and Goldbach-pair densities of primorial-filtered Type-I minorants
   (`sum_primorialTypeIMinorant_period_eq`, `sum_goldbach_primorialTypeIMinorant_period_eq`):**
   - Across one complete period `range (Q₀ * ∏_{p ∈ S} p)` (`∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀`),
     `∑_{n < Q₀ P_S} W_{Q₀, S}(n) = φ(Q₀) P_S (1 - ∑_{p ∈ S} 1 / p)`.
   - Across coprime Goldbach summands `a ∈ range (Q₀ P_S)` (`gcd(a, Q₀ P_S) = 1`),
     `∑ a, W_{Q₀, S}(modComplement (Q₀ P_S) M a) = J_{Q₀}(M) (∏_{p ∈ S} (p - 1)) (1 - ∑_{p ∈ S, p ∤ M} 1 / (p - 1))`.

3. **Sharp `O(1 / log z₀)` Mertens shell sandwich and the `z₀ = D^(1 / e)` Type-I sign-flip window
   (`mertens_shell_reciprocal_sandwich`,
   `primorialTypeIMinorant_period_neg_of_subthreshold`,
   `primorialTypeIMinorant_period_pos_of_superthreshold`):**
   - For `2 ≤ z₀ ≤ D` and `S_{z₀, D} = (Ioc z₀ D).filter Nat.Prime`,
     `logLog D - logLog z₀ - (3 C₁ + 1) / log z₀ ≤ ∑_{p ∈ S_{z₀, D}} 1 / p ≤ logLog D - logLog z₀ + 3 C₁ / log z₀`.
   - Consequently, `W_{Q₀, S_{z₀, D}}` has strictly negative periodic mean below the `D^(1 / e)`
     threshold (`1 + (3 C₁ + 1) / log z₀ < logLog D - logLog z₀`, ruling out every Nyquist-admissible
     primorial `Q₀ = ∏_{p ≤ z₀} p ≤ M`) and strictly positive periodic mean above `D^(1 / e)`
     (`logLog D - logLog z₀ + 3 C₁ / log z₀ < 1`).
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Asymmetric Bilinear Torsion-Fejér Functional, Duality, and Rank-`2` Co-Linearity -/

/-- Asymmetric bilinear target Goldbach correlation `∑_{1 ≤ a < M} u(a) v(M - a)`. -/
def bilinearTargetGoldbach (M : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Ico 1 M, u a * v (M - a)

/-- Asymmetric congruent off-target Fejér remainder on `ℤ/(Q₀ R')ℤ`. -/
def congruentFejerBilinearOffTarget (Q₀ R' L M : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ n₁ ∈ Ico 1 M,
    ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
      (1 / (L : ℝ) ^ 2) *
        ‖∑ j ∈ range L,
          ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
            (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 *
        (u n₁ * v n₂)

/-- Asymmetric bilinear torsion-Fejér major-arc functional on `ℤ/(Q₀ R')ℤ`. -/
def fejerBilinearTorsionMajorArc (Q₀ R' L M : ℕ) (u v : ℕ → ℝ) : ℂ :=
  (1 / (((Q₀ * L : ℕ) : ℂ))) *
    ∑ b ∈ range Q₀,
      ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
          (∑ n ∈ Ico 1 M,
            (u n : ℂ) *
              ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) *
          (∑ n ∈ Ico 1 M,
            (v n : ℂ) *
              ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) *
          ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))

/-- Diagonal specialization `v = u` recovers `fejerTorsionMajorArc`. -/
theorem fejerBilinearTorsionMajorArc_diag_eq (Q₀ R' L M : ℕ) (u : ℕ → ℝ) :
    fejerBilinearTorsionMajorArc Q₀ R' L M u u = fejerTorsionMajorArc Q₀ R' L M u := by
  unfold fejerBilinearTorsionMajorArc fejerTorsionMajorArc
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun δ _ => ?_
  ring

/-- **Physical-space congruence-Fejér expansion of `fejerBilinearTorsionMajorArc`:**
for arbitrary real weights `u, v : ℕ → ℝ`, `fejerBilinearTorsionMajorArc Q₀ R' L M u v` equals
`bilinearTargetGoldbach M u v + congruentFejerBilinearOffTarget Q₀ R' L M u v`. -/
theorem fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (_hM : 2 ≤ M) (u v : ℕ → ℝ) :
    fejerBilinearTorsionMajorArc Q₀ R' L M u v =
      ((bilinearTargetGoldbach M u v + congruentFejerBilinearOffTarget Q₀ R' L M u v : ℝ) : ℂ) := by
  have hQ0 : 0 < Q₀ := by omega
  have hR0 : 0 < R' := by omega
  have hL0 : 0 < L := by omega
  have hQc : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hRr : (R' : ℝ) ≠ 0 := by exact_mod_cast hR0.ne'
  let N : ℕ := Q₀ * R'
  have hNr_ne : (N : ℝ) ≠ 0 := by dsimp only [N]; push_cast; exact mul_ne_zero hQr hRr
  have htor_phase : ∀ b ∈ range Q₀, ∀ δ ∈ Ioo (-(L : ℤ)) (L : ℤ), ∀ n₁ ∈ Ico 1 M, ∀ n₂ ∈ Ico 1 M,
      ex ((n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
          ex ((n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
          ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) =
        ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
          ex ((δ : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ))) := by
    intro b _ δ hδ n₁ _ n₂ _
    have hδ_gt : -(L : ℤ) < δ := (mem_Ioo.mp hδ).1
    let z : ℤ := (R' : ℤ) * (b : ℤ) + δ + (((Q₀ * R' * L : ℕ) : ℤ))
    have hz_nn : 0 ≤ z := by
      dsimp only [z]
      have hNL : (L : ℤ) ≤ (((Q₀ * R' * L : ℕ) : ℤ)) := by
        have h1 : 1 * L ≤ (Q₀ * R') * L := Nat.mul_le_mul_right L (mul_pos hQ0 hR0)
        rw [one_mul] at h1; exact_mod_cast h1
      have hRb : (0 : ℤ) ≤ (R' : ℤ) * (b : ℤ) := by positivity
      linarith
    let q : ℕ := z.toNat / N
    have hdiv : N * q + torsionFreqIdx Q₀ R' L b δ = z.toNat :=
      Nat.div_add_mod z.toNat N
    have htor_r :
        ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) =
          ((R' : ℝ) * (b : ℝ) + (δ : ℝ)) + (N : ℝ) * ((L : ℝ) - (q : ℝ)) := by
      have h1 : (N : ℤ) * (q : ℤ) + ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℤ) = z := by
        have hc : (N : ℤ) * (q : ℤ) + ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℤ) = (z.toNat : ℤ) := by
          exact_mod_cast hdiv
        rwa [Int.toNat_of_nonneg hz_nn] at hc
      have h1r : (N : ℝ) * (q : ℝ) + ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) =
          (R' : ℝ) * (b : ℝ) + (δ : ℝ) + ((Q₀ : ℝ) * (R' : ℝ)) * (L : ℝ) := by
        dsimp only [z] at h1
        exact_mod_cast h1
      have hNr : (N : ℝ) = (Q₀ : ℝ) * (R' : ℝ) := by dsimp only [N]; push_cast; rfl
      rw [← hNr] at h1r
      linarith
    rw [← ex_add, ← ex_add, ← ex_add]
    have harg :
        (n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ) +
            (n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ) +
            -((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) =
          (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ) +
            (δ : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ))) +
          (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) * ((L : ℤ) - (q : ℤ)) : ℤ) : ℝ) := by
      rw [htor_r]
      have hNr : (N : ℝ) = (Q₀ : ℝ) * (R' : ℝ) := by dsimp only [N]; push_cast; rfl
      push_cast
      apply mul_right_cancel₀ hNr_ne
      rw [add_mul, add_mul, div_mul_cancel₀ _ hNr_ne, div_mul_cancel₀ _ hNr_ne,
        neg_mul, div_mul_cancel₀ _ hNr_ne,
        add_mul, add_mul,
        mul_assoc (δ : ℝ), div_mul_cancel₀ _ hNr_ne,
        hNr, ← mul_assoc (((((n₁ : ℝ) + (n₂ : ℝ) - (M : ℝ)) * (b : ℝ)) / (Q₀ : ℝ))),
        div_mul_cancel₀ _ hQr]
      ring
    rw [harg, ex_add_int]
  unfold fejerBilinearTorsionMajorArc bilinearTargetGoldbach congruentFejerBilinearOffTarget
  change (1 / (((Q₀ * L : ℕ) : ℂ))) *
      ∑ b ∈ range Q₀, ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
          (∑ n ∈ Ico 1 M,
            (u n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
          (∑ n ∈ Ico 1 M,
            (v n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
          ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) = _
  have hexp_bδ : ∀ b ∈ range Q₀,
      ∑ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
          (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
            (∑ n ∈ Ico 1 M,
              (u n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
            (∑ n ∈ Ico 1 M,
              (v n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
            ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) =
        ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * v n₂ : ℝ) : ℂ) *
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
            ((1 / (L : ℂ)) *
              (((‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) := by
    intro b hb
    have hpt : ∀ δ ∈ Ioo (-(L : ℤ)) (L : ℤ),
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
            (∑ n ∈ Ico 1 M,
              (u n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
            (∑ n ∈ Ico 1 M,
              (v n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
            ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) =
          ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
            (((u n₁ * v n₂ : ℝ) : ℂ) *
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
              ((((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
                ex ((δ : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ)))) := by
      intro δ hδ
      have hmul_u :=
        mul_sum (Ico 1 M)
          (fun n => (u n : ℂ) * ex ((n : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)))
          ((((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ))
      rw [hmul_u, sum_mul, sum_mul]
      refine sum_congr rfl fun n₁ hn₁ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun n₂ hn₂ => ?_
      rw [Complex.ofReal_mul]
      calc
        (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) *
            ((u n₁ : ℂ) * ex ((n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
            ((v n₂ : ℂ) * ex ((n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ))) *
            ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)))
          = (((1 - ((|δ| : ℤ) : ℝ) / (L : ℝ) : ℝ)) : ℂ) * ((u n₁ : ℂ) * (v n₂ : ℂ)) *
              (ex ((n₁ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
                ex ((n₂ : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)) *
                ex (-((M : ℝ) * ((torsionFreqIdx Q₀ R' L b δ : ℕ) : ℝ) / (N : ℝ)))) := by ring
        _ = _ := by rw [htor_phase b hb δ hδ n₁ hn₁ n₂ hn₂]; ring
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun n₂ _ => ?_
    rw [← mul_sum,
      fejer_double_sum_eq_tent_sum hL (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ))]
    have hj_comm :
        (∑ j ∈ range L,
            ex ((j : ℝ) * (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) / (N : ℝ)))) =
          ∑ j ∈ range L,
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ)) := by
      refine sum_congr rfl fun j _ => ?_
      congr 1; ring
    rw [hj_comm, mul_assoc]
  rw [sum_congr rfl hexp_bδ, sum_comm]
  have hb_orth : ∀ n₁ ∈ Ico 1 M,
      ∑ b ∈ range Q₀, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * v n₂ : ℝ) : ℂ) *
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
            ((1 / (L : ℂ)) *
              (((‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
        (Q₀ : ℂ) *
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀),
            ((u n₁ * v n₂ : ℝ) : ℂ) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) := by
    intro n₁ _
    rw [sum_comm]
    have hrow : ∀ n₂ ∈ Ico 1 M,
        ∑ b ∈ range Q₀,
            ((u n₁ * v n₂ : ℝ) : ℂ) *
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
          (Q₀ : ℂ) *
            (if (n₁ + n₂) % Q₀ = M % Q₀ then
              ((u n₁ * v n₂ : ℝ) : ℂ) *
                ((1 / (L : ℂ)) *
                  (((‖∑ j ∈ range L,
                      ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ))
             else 0) := by
      intro n₂ _
      let C₁₂ : ℂ :=
        ((u n₁ * v n₂ : ℝ) : ℂ) *
          ((1 / (L : ℂ)) *
            (((‖∑ j ∈ range L,
                ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ))
      have hpull : ∀ b : ℕ,
          ((u n₁ * v n₂ : ℝ) : ℂ) *
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
            C₁₂ * ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) :=
        fun _ => by dsimp only [C₁₂]; ring
      simp_rw [hpull]
      rw [← mul_sum]
      have hsum_b :
          ∑ b ∈ range Q₀,
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
            if (n₁ + n₂) % Q₀ = M % Q₀ then (Q₀ : ℂ) else 0 := by
        let d : ℤ := ((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)
        let rem : ℤ := d % (Q₀ : ℤ)
        let quo : ℤ := d / (Q₀ : ℤ)
        have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ0
        have hrem_lo : 0 ≤ rem := Int.emod_nonneg d hQz.ne'
        have hrem_hi : rem < (Q₀ : ℤ) := Int.emod_lt_of_pos d hQz
        have hd_eq : d = rem + (Q₀ : ℤ) * quo := (Int.emod_add_mul_ediv d (Q₀ : ℤ)).symm
        have hbt : ∀ b : ℕ,
            ex ((d : ℝ) * (b : ℝ) / (Q₀ : ℝ)) = ex ((rem : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := fun b => by
          have harg : (d : ℝ) * (b : ℝ) / (Q₀ : ℝ) =
              (rem : ℝ) * (b : ℝ) / (Q₀ : ℝ) + (((quo * (b : ℤ) : ℤ) : ℝ)) := by
            have hdc : (d : ℝ) = (rem : ℝ) + (Q₀ : ℝ) * (quo : ℝ) := by exact_mod_cast hd_eq
            rw [hdc]; push_cast
            apply mul_right_cancel₀ hQr
            rw [div_mul_cancel₀ _ hQr, add_mul, add_mul, div_mul_cancel₀ _ hQr]
            ring
          rw [harg, ex_add_int]
        change ∑ b ∈ range Q₀, ex ((d : ℝ) * (b : ℝ) / (Q₀ : ℝ)) = _
        simp_rw [hbt]
        rw [sum_ex_mul_div hQ0 (abs_lt.mpr ⟨by linarith only [hrem_lo, hQz], hrem_hi⟩)]
        have hiff : (rem = 0) ↔ (n₁ + n₂) % Q₀ = M % Q₀ := by
          rw [← Int.dvd_iff_emod_eq_zero]
          have hA : ((n₁ + n₂ : ℕ) : ℤ) =
              (Q₀ : ℤ) * (((n₁ + n₂) / Q₀ : ℕ) : ℤ) + (((n₁ + n₂) % Q₀ : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod (n₁ + n₂) Q₀).symm
          have hB : (M : ℤ) = (Q₀ : ℤ) * ((M / Q₀ : ℕ) : ℤ) + ((M % Q₀ : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod M Q₀).symm
          have h1lt : (n₁ + n₂) % Q₀ < Q₀ := Nat.mod_lt _ hQ0
          have h2lt : M % Q₀ < Q₀ := Nat.mod_lt _ hQ0
          constructor
          · rintro ⟨k, hk⟩
            dsimp only [d] at hk
            set t : ℤ := k - ((((n₁ + n₂) / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ))
            have htd : (((n₁ + n₂) % Q₀ : ℕ) : ℤ) - ((M % Q₀ : ℕ) : ℤ) = (Q₀ : ℤ) * t := by
              dsimp only [t]; linarith
            have ht0 : t = 0 := by
              have hlo : -(Q₀ : ℤ) < (Q₀ : ℤ) * t := by rw [← htd]; omega
              have hhi : (Q₀ : ℤ) * t < (Q₀ : ℤ) := by rw [← htd]; omega
              by_contra hne
              rcases lt_or_gt_of_ne hne with hn | hp
              · have hle : t ≤ -1 := by omega
                nlinarith
              · have hge : 1 ≤ t := by omega
                nlinarith
            rw [ht0, mul_zero] at htd; omega
          · intro heq
            exact ⟨(((n₁ + n₂) / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ),
              by dsimp only [d]; rw [hA, hB, heq]; ring⟩
        by_cases hmod : (n₁ + n₂) % Q₀ = M % Q₀
        · rw [if_pos (hiff.mpr hmod), if_pos hmod]
        · rw [if_neg (fun h => hmod (hiff.mp h)), if_neg hmod]
      rw [hsum_b]
      by_cases hmod : (n₁ + n₂) % Q₀ = M % Q₀
      · rw [if_pos hmod, if_pos hmod]; dsimp only [C₁₂]; ring
      · rw [if_neg hmod, if_neg hmod, mul_zero, mul_zero]
    rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
  rw [sum_congr rfl hb_orth, ← mul_sum]
  have hpre : (1 / (((Q₀ * L : ℕ) : ℂ))) * (Q₀ : ℂ) = 1 / (L : ℂ) := by
    push_cast
    rw [← one_div_mul_one_div, mul_comm (1 / (Q₀ : ℂ)), mul_assoc, one_div_mul_cancel hQc, mul_one]
  rw [← mul_assoc, hpre, mul_sum]
  have hsplit_target : ∀ n₁ ∈ Ico 1 M,
      (1 / (L : ℂ)) *
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀),
            ((u n₁ * v n₂ : ℝ) : ℂ) *
              ((1 / (L : ℂ)) *
                (((‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)) =
        ((u n₁ * v (M - n₁) : ℝ) : ℂ) +
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
            ((((1 / (L : ℝ) ^ 2) *
                ‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 *
                (u n₁ * v n₂) : ℝ)) : ℂ) := by
    intro n₁ hn₁
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    have hsp := (sum_filter_add_sum_filter_not
      ((Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀))
      (fun n₂ => n₁ + n₂ = M)
      (fun n₂ =>
        ((u n₁ * v n₂ : ℝ) : ℂ) *
          ((1 / (L : ℂ)) *
            (((‖∑ j ∈ range L,
                ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))‖ ^ 2 : ℝ)) : ℂ)))).symm
    rw [hsp, mul_add]
    congr 1
    · have hsing :
          ((Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀)).filter (fun n₂ => n₁ + n₂ = M) =
            {M - n₁} := by
        ext n₂
        simp only [mem_filter, mem_Ico, mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩; omega
        · rintro rfl
          exact ⟨⟨⟨by omega, by omega⟩, by rw [show n₁ + (M - n₁) = M by omega]⟩, by omega⟩
      rw [hsing, sum_singleton]
      have hz0 : (((n₁ + (M - n₁) : ℕ) : ℤ) - (M : ℤ)) = 0 := by omega
      rw [hz0]
      simp only [Int.cast_zero, zero_mul, zero_div, ex_zero, sum_const, card_range, nsmul_eq_mul,
        mul_one, Complex.norm_natCast]
      push_cast
      calc
        (1 / (L : ℂ)) * ((u n₁ : ℂ) * (v (M - n₁) : ℂ) * ((1 / (L : ℂ)) * (L : ℂ) ^ 2))
          = (u n₁ : ℂ) * (v (M - n₁) : ℂ) *
              (((1 / (L : ℂ)) * (L : ℂ)) * ((1 / (L : ℂ)) * (L : ℂ))) := by ring
        _ = (u n₁ : ℂ) * (v (M - n₁) : ℂ) := by
              rw [one_div_mul_cancel hLc, one_mul, mul_one]
    · rw [filter_filter, mul_sum]
      refine sum_congr rfl fun n₂ _ => ?_
      push_cast
      ring
  rw [sum_congr rfl hsplit_target, sum_add_distrib]
  dsimp only [N]
  push_cast
  rfl

/-- **Exact realness of `fejerBilinearTorsionMajorArc` for arbitrary asymmetric real weights:**
even when `u ≠ v`, summing over `(b, δ) ∈ range Q₀ ×ˢ Ioo (-L) L` eliminates all imaginary parts. -/
theorem im_fejerBilinearTorsionMajorArc_eq_zero {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (hM : 2 ≤ M) (u v : ℕ → ℝ) :
    (fejerBilinearTorsionMajorArc Q₀ R' L M u v).im = 0 := by
  rw [fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum hQ₀ hR' hL hM u v, Complex.ofReal_im]

/-- **Exact `L ↔ R' - L` asymmetric bilinear torsion-Fejér reflection duality (`1 ≤ L < R'`,
`M - 1 ≤ Q₀ * R'`):**
`L² ℱ(L; u, v) - (R' - L)² ℱ(R' - L; u, v) = R' (2 L - R') G(u, v; M)`. -/
theorem fejerBilinearTorsionMajorArc_reflect_duality_eq {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hL : 1 ≤ L) (hLR' : L < R') (hM : 2 ≤ M) (hnyq : M - 1 ≤ Q₀ * R')
    (u v : ℕ → ℝ) :
    ((L : ℂ) ^ 2) * fejerBilinearTorsionMajorArc Q₀ R' L M u v -
        ((((R' - L : ℕ) : ℂ)) ^ 2) * fejerBilinearTorsionMajorArc Q₀ R' (R' - L) M u v =
      ((R' : ℂ) * (2 * (L : ℂ) - (R' : ℂ))) * (bilinearTargetGoldbach M u v : ℂ) := by
  have hR' : 1 ≤ R' := by omega
  have hRL : 1 ≤ R' - L := by omega
  have hQ0 : 0 < Q₀ := by omega
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hLr_ne : (L : ℝ) ≠ 0 := by positivity
  have hRLr_ne : (((R' - L : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum hQ₀ hR' hL hM u v,
    fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum hQ₀ hR' hRL hM u v]
  have hcancel_sq : ∀ {c x y : ℝ}, c ≠ 0 → c ^ 2 * ((1 / c ^ 2) * x * y) = x * y := by
    intro c x y hc
    have h1 : c ^ 2 * (1 / c ^ 2) = 1 := mul_one_div_cancel (pow_ne_zero 2 hc)
    calc
      c ^ 2 * ((1 / c ^ 2) * x * y) = (c ^ 2 * (1 / c ^ 2)) * x * y := by ring
      _ = x * y := by rw [h1, one_mul]
  have hoff_eq :
      ((L : ℝ) ^ 2) * congruentFejerBilinearOffTarget Q₀ R' L M u v =
        ((((R' - L : ℕ) : ℝ)) ^ 2) * congruentFejerBilinearOffTarget Q₀ R' (R' - L) M u v := by
    unfold congruentFejerBilinearOffTarget
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n₁ hn₁ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n₂ hn₂ => ?_
    rw [hcancel_sq hLr_ne, hcancel_sq hRLr_ne]
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    obtain ⟨hn₂_ico, hmod_eq, hne_M⟩ := mem_filter.mp hn₂
    obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂_ico
    have hQdvd : (Q₀ : ℤ) ∣ (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) := by
      have hA : ((n₁ + n₂ : ℕ) : ℤ) =
          (Q₀ : ℤ) * (((n₁ + n₂) / Q₀ : ℕ) : ℤ) + (((n₁ + n₂) % Q₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod (n₁ + n₂) Q₀).symm
      have hB : (M : ℤ) = (Q₀ : ℤ) * ((M / Q₀ : ℕ) : ℤ) + ((M % Q₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod M Q₀).symm
      exact ⟨(((n₁ + n₂) / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ),
        by rw [hA, hB, hmod_eq]; ring⟩
    obtain ⟨k, hk⟩ := hQdvd
    have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
    have hk_lt : |k| < (R' : ℤ) := by
      have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ0
      have hQR_bound : |((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)| < ((Q₀ * R' : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hk, abs_mul, abs_of_pos hQz] at hQR_bound
      have hQRz : ((Q₀ * R' : ℕ) : ℤ) = (Q₀ : ℤ) * (R' : ℤ) := by push_cast; rfl
      rw [hQRz] at hQR_bound
      nlinarith [abs_nonneg k]
    have hcancel_j : ∀ j : ℕ,
        ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) =
          ex ((k : ℝ) * (j : ℝ) / (R' : ℝ)) := fun j => by
      rw [hk]; congr 1; push_cast
      rw [mul_assoc, mul_div_mul_left _ _ hQr]
    simp_rw [hcancel_j]
    rw [fejer_norm_sq_reflect_eq hL hLR' hk_ne0 hk_lt]
  have hreal_id :
      ((L : ℝ) ^ 2) * (bilinearTargetGoldbach M u v + congruentFejerBilinearOffTarget Q₀ R' L M u v) -
        ((((R' - L : ℕ) : ℝ)) ^ 2) *
          (bilinearTargetGoldbach M u v + congruentFejerBilinearOffTarget Q₀ R' (R' - L) M u v) =
      ((R' : ℝ) * (2 * (L : ℝ) - (R' : ℝ))) * bilinearTargetGoldbach M u v := by
    rw [mul_add, mul_add, hoff_eq, Nat.cast_sub hLR'.le]
    ring
  have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal_id
  push_cast at hcast ⊢
  exact hcast

/-- **Exact `100%` bilinear Goldbach recovery at full overlap bandwidth `L = R'` (`M - 1 ≤ Q₀ * R'`):**
`fejerBilinearTorsionMajorArc Q₀ R' R' M u v = bilinearTargetGoldbach M u v`. -/
theorem fejerBilinearTorsionMajorArc_full_bandwidth_eq {Q₀ R' M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hM : 2 ≤ M) (hnyq : M - 1 ≤ Q₀ * R') (u v : ℕ → ℝ) :
    fejerBilinearTorsionMajorArc Q₀ R' R' M u v = (bilinearTargetGoldbach M u v : ℂ) := by
  have hQ0 : 0 < Q₀ := by omega
  have hR0 : 0 < R' := by omega
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  rw [fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum hQ₀ hR' hR' hM u v]
  congr 1
  have hoff_zero : congruentFejerBilinearOffTarget Q₀ R' R' M u v = 0 := by
    unfold congruentFejerBilinearOffTarget
    refine sum_eq_zero fun n₁ hn₁ => sum_eq_zero fun n₂ hn₂ => ?_
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    obtain ⟨hn₂_ico, hmod_eq, hne_M⟩ := mem_filter.mp hn₂
    obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂_ico
    have hQdvd : (Q₀ : ℤ) ∣ (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) := by
      have hA : ((n₁ + n₂ : ℕ) : ℤ) =
          (Q₀ : ℤ) * (((n₁ + n₂) / Q₀ : ℕ) : ℤ) + (((n₁ + n₂) % Q₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod (n₁ + n₂) Q₀).symm
      have hB : (M : ℤ) = (Q₀ : ℤ) * ((M / Q₀ : ℕ) : ℤ) + ((M % Q₀ : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod M Q₀).symm
      exact ⟨(((n₁ + n₂) / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ),
        by rw [hA, hB, hmod_eq]; ring⟩
    obtain ⟨k, hk⟩ := hQdvd
    have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
    have hk_lt : |k| < (R' : ℤ) := by
      have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ0
      have hQR_bound : |((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)| < ((Q₀ * R' : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hk, abs_mul, abs_of_pos hQz] at hQR_bound
      have hQRz : ((Q₀ * R' : ℕ) : ℤ) = (Q₀ : ℤ) * (R' : ℤ) := by push_cast; rfl
      rw [hQRz] at hQR_bound
      nlinarith [abs_nonneg k]
    have hcancel_j : ∀ j : ℕ,
        ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) =
          ex ((k : ℝ) * (j : ℝ) / (R' : ℝ)) := fun j => by
      rw [hk]; congr 1; push_cast
      rw [mul_assoc, mul_div_mul_left _ _ hQr]
    simp_rw [hcancel_j]
    rw [sum_ex_mul_div hR0 hk_lt, if_neg hk_ne0, norm_zero]
    ring
  rw [hoff_zero, add_zero]

private lemma bilinearTargetGoldbach_linear_right (M : ℕ) (u v₁ v₂ : ℕ → ℝ) (c₁ c₂ : ℝ) :
    bilinearTargetGoldbach M u (fun n => c₁ * v₁ n + c₂ * v₂ n) =
      c₁ * bilinearTargetGoldbach M u v₁ + c₂ * bilinearTargetGoldbach M u v₂ := by
  unfold bilinearTargetGoldbach
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

private lemma congruentFejerBilinearOffTarget_linear_right
    (Q₀ R' L M : ℕ) (u v₁ v₂ : ℕ → ℝ) (c₁ c₂ : ℝ) :
    congruentFejerBilinearOffTarget Q₀ R' L M u (fun n => c₁ * v₁ n + c₂ * v₂ n) =
      c₁ * congruentFejerBilinearOffTarget Q₀ R' L M u v₁ +
        c₂ * congruentFejerBilinearOffTarget Q₀ R' L M u v₂ := by
  unfold congruentFejerBilinearOffTarget
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n₂ _ => ?_
  ring

private lemma congruentFejerBilinearOffTarget_nonneg
    {Q₀ R' L M : ℕ} {u v : ℕ → ℝ}
    (hu : ∀ n ∈ Ico 1 M, 0 ≤ u n) (hv : ∀ n ∈ Ico 1 M, 0 ≤ v n) :
    0 ≤ congruentFejerBilinearOffTarget Q₀ R' L M u v := by
  unfold congruentFejerBilinearOffTarget
  refine sum_nonneg fun n₁ hn₁ => sum_nonneg fun n₂ hn₂ => ?_
  have hn₂_ico : n₂ ∈ Ico 1 M := (mem_filter.mp hn₂).1
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (hu n₁ hn₁) (hv n₂ hn₂_ico))

/-- **Rank-`2` Buchstab–dilation co-linearity collapse in the bilinear torsion-Fejér circle method:**
for every combination `v_{α, β}(n) = α (P(n) - S(n)) + β (P(n) + S(n))`, the target prime-pair main
term `G(u, P; M)` and off-target prime-pair remainder `congruentFejerBilinearOffTarget ... u P` share
the identical scalar `(α + β)`, so setting `α + β = 0` annihilates `(α + β) G(u, P; M) = 0`. -/
theorem bilinear_fejer_buchstab_dilation_colinearity_collapse {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (hM : 2 ≤ M)
    (u P S : ℕ → ℝ) (α β : ℝ) :
    (α + β) * bilinearTargetGoldbach M u P =
      (fejerBilinearTorsionMajorArc Q₀ R' L M u
        (fun n => α * (P n - S n) + β * (P n + S n))).re -
      (α + β) * congruentFejerBilinearOffTarget Q₀ R' L M u P +
      (α - β) * (bilinearTargetGoldbach M u S +
        congruentFejerBilinearOffTarget Q₀ R' L M u S) := by
  have hfun :
      (fun n => α * (P n - S n) + β * (P n + S n)) =
        (fun n => (α + β) * P n + (β - α) * S n) := by
    ext n; ring
  rw [hfun,
    fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum hQ₀ hR' hL hM u _,
    Complex.ofReal_re,
    bilinearTargetGoldbach_linear_right,
    congruentFejerBilinearOffTarget_linear_right]
  ring

/-- **Pure Buchstab off-target sign-reversal obstruction (`α = 1, β = 0`):**
pairing `u ≥ 0` against `P - S` (`S ≥ 0`) leaves the entire off-target prime-pair subtraction
`-congruentFejerBilinearOffTarget Q₀ R' L M u P` unreduced while decreasing the torsion-Fejér
major-arc value by `G(u, S; M) + congruentFejerBilinearOffTarget Q₀ R' L M u S ≥ 0`. -/
theorem bilinear_fejer_buchstab_offTarget_sign_reversal {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (hM : 2 ≤ M)
    {u P S : ℕ → ℝ} (hu : ∀ n ∈ Ico 1 M, 0 ≤ u n) (hS : ∀ n ∈ Ico 1 M, 0 ≤ S n) :
    bilinearTargetGoldbach M u P =
      (fejerBilinearTorsionMajorArc Q₀ R' L M u (fun n => P n - S n)).re +
        bilinearTargetGoldbach M u S +
        congruentFejerBilinearOffTarget Q₀ R' L M u S -
        congruentFejerBilinearOffTarget Q₀ R' L M u P ∧
      (fejerBilinearTorsionMajorArc Q₀ R' L M u (fun n => P n - S n)).re ≤
        (fejerBilinearTorsionMajorArc Q₀ R' L M u P).re := by
  have hcol := bilinear_fejer_buchstab_dilation_colinearity_collapse hQ₀ hR' hL hM u P S 1 0
  have hfun : (fun n => (1 : ℝ) * (P n - S n) + (0 : ℝ) * (P n + S n)) = (fun n => P n - S n) := by
    ext n; ring
  rw [hfun] at hcol
  have hP := congrArg Complex.re
    (fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum hQ₀ hR' hL hM u P)
  rw [Complex.ofReal_re] at hP
  have hGS_nn : 0 ≤ bilinearTargetGoldbach M u S := by
    unfold bilinearTargetGoldbach
    refine sum_nonneg fun a ha => ?_
    obtain ⟨ha1, haM⟩ := mem_Ico.mp ha
    exact mul_nonneg (hu a ha) (hS (M - a) (mem_Ico.mpr ⟨by omega, by omega⟩))
  have hRS_nn := congruentFejerBilinearOffTarget_nonneg (Q₀ := Q₀) (R' := R') (L := L) hu hS
  refine ⟨by linarith [hcol], by linarith [hcol, hP, hGS_nn, hRS_nn]⟩

/-- **Dilation-majorant semiprime-subtracted Goldbach positivity bridge (`α = 0, β = 1`):**
for `v = P + S`, dominating `congruentFejerBilinearOffTarget Q₀ R' L M u (P + S) + G(u, S; M)` by
`(fejerBilinearTorsionMajorArc Q₀ R' L M u (P + S)).re` directly forces `0 < G(u, P; M)`. -/
theorem dilation_majorant_sub_offTarget_implies_goldbach_pos {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (hM : 2 ≤ M)
    {u P S : ℕ → ℝ}
    (hdom :
      congruentFejerBilinearOffTarget Q₀ R' L M u (fun n => P n + S n) +
          bilinearTargetGoldbach M u S <
        (fejerBilinearTorsionMajorArc Q₀ R' L M u (fun n => P n + S n)).re) :
    0 < bilinearTargetGoldbach M u P := by
  have hcol := bilinear_fejer_buchstab_dilation_colinearity_collapse hQ₀ hR' hL hM u P S 0 1
  have hfun : (fun n => (0 : ℝ) * (P n - S n) + (1 : ℝ) * (P n + S n)) = (fun n => P n + S n) := by
    ext n; ring
  rw [hfun] at hcol
  have hlin := congruentFejerBilinearOffTarget_linear_right Q₀ R' L M u P S 1 1
  have hfun2 : (fun n => (1 : ℝ) * P n + (1 : ℝ) * S n) = (fun n => P n + S n) := by
    ext n; ring
  rw [hfun2] at hlin
  linarith [hcol, hlin, hdom]

/-! ## §2. Exact Periodic and Goldbach-Pair Densities of Primorial-Filtered Type-I Minorants -/

/-- Primorial-filtered Type-I linear prime-divisor minorant: `0` when `¬ n.Coprime Q₀`, and
`1 - #{p ∈ S : p ∣ n}` when `n.Coprime Q₀`. -/
def primorialTypeIMinorant (Q₀ : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  if n.Coprime Q₀ then 1 - ((S.filter (fun p => p ∣ n)).card : ℝ) else 0

/-- Modular Goldbach complement `(M + (N - a % N)) % N` in `range N` (`0 < N`). -/
def modComplement (N M a : ℕ) : ℕ :=
  (M + (N - a % N)) % N

/-- Number of mod-`Q₀` Goldbach residues `b ∈ range Q₀` with both `b` and `M - b mod Q₀` coprime to
`Q₀`. -/
def modGoldbachCoprimeCount (Q₀ M : ℕ) : ℕ :=
  ((range Q₀).filter (fun b => b.Coprime Q₀ ∧ (modComplement Q₀ M b).Coprime Q₀)).card

private lemma card_range_mul_coprime_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) (K : ℕ) :
    ((range (Q₀ * K)).filter (fun n => n.Coprime Q₀)).card = Q₀.totient * K := by
  have hQ0 : 0 < Q₀ := by omega
  have hbij :
      ((range (Q₀ * K)).filter (fun n => n.Coprime Q₀)).card =
        (range K ×ˢ ((range Q₀).filter (fun r => r.Coprime Q₀))).card := by
    refine Finset.card_bij
      (fun n _ => (n / Q₀, n % Q₀))
      (fun n hn => by
        obtain ⟨hn_lt, hcop⟩ := mem_filter.mp hn
        have hlt := mem_range.mp hn_lt
        have hq_lt : n / Q₀ < K := (Nat.div_lt_iff_lt_mul hQ0).mpr (by linarith)
        have hr_lt : n % Q₀ < Q₀ := Nat.mod_lt n hQ0
        have hr_cop : (n % Q₀).Coprime Q₀ := by
          rw [Nat.Coprime, ← Nat.gcd_rec Q₀ n, Nat.gcd_comm]
          exact hcop
        exact mem_product.mpr ⟨mem_range.mpr hq_lt, mem_filter.mpr ⟨mem_range.mpr hr_lt, hr_cop⟩⟩)
      (fun n₁ _ n₂ _ heq => by
        have h1 := Prod.mk.inj heq
        have hd1 := (Nat.div_add_mod n₁ Q₀).symm
        have hd2 := (Nat.div_add_mod n₂ Q₀).symm
        rw [h1.1, h1.2] at hd1
        exact hd1.trans hd2.symm)
      (fun ⟨q, r⟩ hqr => by
        obtain ⟨hq, hr_f⟩ := mem_product.mp hqr
        obtain ⟨hr, hr_cop⟩ := mem_filter.mp hr_f
        dsimp only at hq hr hr_cop
        have hq_lt := mem_range.mp hq
        have hr_lt := mem_range.mp hr
        have hn_lt : Q₀ * q + r < Q₀ * K := by
          have h1 : Q₀ * (q + 1) ≤ Q₀ * K := Nat.mul_le_mul_left Q₀ (by omega)
          linarith
        have hdiv : (Q₀ * q + r) / Q₀ = q := by
          rw [Nat.mul_add_div hQ0, Nat.div_eq_of_lt hr_lt, add_zero]
        have hmod : (Q₀ * q + r) % Q₀ = r := by
          rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
        have hn_cop : (Q₀ * q + r).Coprime Q₀ := by
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
          exact hr_cop
        exact ⟨Q₀ * q + r, mem_filter.mpr ⟨mem_range.mpr hn_lt, hn_cop⟩,
          Prod.ext hdiv hmod⟩)
  rw [hbij, card_product, card_range, mul_comm]
  congr 1
  rw [Nat.totient]
  congr 1
  ext r
  simp only [mem_filter, Nat.coprime_comm]

private lemma card_range_mul_coprime_dvd_prime_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) {p : ℕ} (hpS : p ∈ S) :
    ((range (Q₀ * ∏ q ∈ S, q)).filter (fun n => n.Coprime Q₀ ∧ p ∣ n)).card =
      Q₀.totient * ∏ q ∈ S.erase p, q := by
  obtain ⟨hp_pr, hp_ndvd⟩ := hS p hpS
  have hp0 : 0 < p := hp_pr.pos
  have hp_cop : Nat.Coprime p Q₀ := hp_pr.coprime_iff_not_dvd.mpr hp_ndvd
  let P' : ℕ := ∏ q ∈ S.erase p, q
  have hP_split : (∏ q ∈ S, q) = p * P' := (Finset.mul_prod_erase S id hpS).symm
  have hbij :
      ((range (Q₀ * ∏ q ∈ S, q)).filter (fun n => n.Coprime Q₀ ∧ p ∣ n)).card =
        ((range (Q₀ * P')).filter (fun m => m.Coprime Q₀)).card := by
    refine Finset.card_bij
      (fun n _ => n / p)
      (fun n hn => by
        obtain ⟨hn_r, hcop, hdvd⟩ := mem_filter.mp hn
        have hn_lt := mem_range.mp hn_r
        rw [hP_split, show Q₀ * (p * P') = p * (Q₀ * P') by ring] at hn_lt
        obtain ⟨m, rfl⟩ := hdvd
        rw [Nat.mul_div_right m hp0]
        have hm_lt : m < Q₀ * P' := (Nat.mul_lt_mul_left hp0).mp hn_lt
        have hm_cop : m.Coprime Q₀ := (Nat.coprime_mul_iff_left.mp hcop).2
        exact mem_filter.mpr ⟨mem_range.mpr hm_lt, hm_cop⟩)
      (fun n₁ hn₁ n₂ hn₂ heq => by
        obtain ⟨_, _, k₁, rfl⟩ := mem_filter.mp hn₁
        obtain ⟨_, _, k₂, rfl⟩ := mem_filter.mp hn₂
        rw [Nat.mul_div_right k₁ hp0, Nat.mul_div_right k₂ hp0] at heq
        rw [heq])
      (fun m hm => by
        obtain ⟨hm_r, hm_cop⟩ := mem_filter.mp hm
        have hm_lt := mem_range.mp hm_r
        have hpm_lt : p * m < Q₀ * ∏ q ∈ S, q := by
          rw [hP_split, show Q₀ * (p * P') = p * (Q₀ * P') by ring]
          exact (Nat.mul_lt_mul_left hp0).mpr hm_lt
        have hpm_cop : (p * m).Coprime Q₀ := Nat.coprime_mul_iff_left.mpr ⟨hp_cop, hm_cop⟩
        exact ⟨p * m, mem_filter.mpr ⟨mem_range.mpr hpm_lt, hpm_cop, dvd_mul_right p m⟩,
          Nat.mul_div_right m hp0⟩)
  rw [hbij, card_range_mul_coprime_eq hQ₀ P']

/-- **Exact single-period density of `primorialTypeIMinorant` (`Q₀ ≥ 1`):**
across one full period `range (Q₀ * ∏_{p ∈ S} p)` (`∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀`),
`∑_{n < Q₀ P_S} W_{Q₀, S}(n) = φ(Q₀) P_S (1 - ∑_{p ∈ S} 1 / p)`. -/
theorem sum_primorialTypeIMinorant_period_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) :
    ∑ n ∈ range (Q₀ * ∏ p ∈ S, p), primorialTypeIMinorant Q₀ S n =
      (Q₀.totient : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) *
        (1 - ∑ p ∈ S, (1 / (p : ℝ))) := by
  let P_S : ℕ := ∏ p ∈ S, p
  change ∑ n ∈ range (Q₀ * P_S), primorialTypeIMinorant Q₀ S n =
    (Q₀.totient : ℝ) * (P_S : ℝ) * (1 - ∑ p ∈ S, (1 / (p : ℝ)))
  unfold primorialTypeIMinorant
  rw [← sum_filter]
  let C := (range (Q₀ * P_S)).filter (fun n => n.Coprime Q₀)
  have hcard_rewrite : ∀ n ∈ C,
      (1 : ℝ) - ((S.filter (fun p => p ∣ n)).card : ℝ) =
        (1 : ℝ) - ∑ p ∈ S, (if p ∣ n then (1 : ℝ) else 0) := by
    intro n _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl hcard_rewrite, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
  have hC_card : (C.card : ℝ) = (Q₀.totient : ℝ) * (P_S : ℝ) := by
    exact_mod_cast card_range_mul_coprime_eq hQ₀ P_S
  have hp_each : ∀ p ∈ S,
      ∑ n ∈ C, (if p ∣ n then (1 : ℝ) else 0) =
        (Q₀.totient : ℝ) * (P_S : ℝ) * (1 / (p : ℝ)) := by
    intro p hp
    have hp_pr : p.Prime := (hS p hp).1
    have hpr_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
    have hcnt := card_range_mul_coprime_dvd_prime_eq hQ₀ hS hp
    change (((range (Q₀ * P_S)).filter (fun n => n.Coprime Q₀ ∧ p ∣ n)).card : ℝ) = _
    rw [hcnt]
    have hsplit : (P_S : ℝ) = (p : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) := by
      have hn : P_S = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hp).symm
      exact_mod_cast hn
    rw [Nat.cast_mul, hsplit]
    calc
      (Q₀.totient : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ)
        = (Q₀.totient : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) * ((p : ℝ) * (1 / (p : ℝ))) := by
            rw [mul_one_div_cancel hpr_ne, mul_one]
      _ = (Q₀.totient : ℝ) * ((p : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ)) * (1 / (p : ℝ)) := by
            ring
  rw [hC_card, sum_congr rfl hp_each, ← mul_sum]
  ring

private lemma add_modComplement_mod {N : ℕ} (hN : 0 < N) (M a : ℕ) :
    (a + modComplement N M a) % N = M % N := by
  have hlt : a % N < N := Nat.mod_lt a hN
  have hsum : a % N + (M + (N - a % N)) = M + N := by omega
  calc
    (a + modComplement N M a) % N
      = (a % N + ((M + (N - a % N)) % N) % N) % N := Nat.add_mod a _ N
    _ = (a % N + (M + (N - a % N)) % N) % N := by rw [Nat.mod_mod]
    _ = ((a % N) % N + (M + (N - a % N)) % N) % N := by rw [Nat.mod_eq_of_lt hlt]
    _ = (a % N + (M + (N - a % N))) % N := (Nat.add_mod _ _ N).symm
    _ = M % N := by rw [hsum, Nat.add_mod_right]

private lemma modComplement_mod_of_dvd {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (hdvd : d ∣ N)
    (M a : ℕ) :
    (modComplement N M a) % d = modComplement d M a := by
  let b : ℕ := (modComplement N M a) % d
  let c : ℕ := modComplement d M a
  have hb_lt : b < d := Nat.mod_lt _ hd
  have hc_lt : c < d := Nat.mod_lt _ hd
  have hab : (a + b) % d = M % d := by
    dsimp only [b]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      ← Nat.mod_mod_of_dvd (a + modComplement N M a) hdvd,
      add_modComplement_mod hN M a, Nat.mod_mod_of_dvd M hdvd]
  have hac : (a + c) % d = M % d := add_modComplement_mod hd M a
  have heq_mod : (a + b) % d = (a + c) % d := hab.trans hac.symm
  by_contra hne
  have h1 := (Nat.div_add_mod (a + b) d).symm
  have h2 := (Nat.div_add_mod (a + c) d).symm
  rw [heq_mod] at h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq_lt : (a + b) / d < (a + c) / d := by
      by_contra hge
      have hmul : d * ((a + c) / d) ≤ d * ((a + b) / d) := Nat.mul_le_mul_left d (by omega)
      omega
    have hmul_ge : d * ((a + b) / d + 1) ≤ d * ((a + c) / d) :=
      Nat.mul_le_mul_left d (by omega)
    have hexp : d * ((a + b) / d + 1) = d * ((a + b) / d) + d := by ring
    omega
  · have hq_lt : (a + c) / d < (a + b) / d := by
      by_contra hge
      have hmul : d * ((a + b) / d) ≤ d * ((a + c) / d) := Nat.mul_le_mul_left d (by omega)
      omega
    have hmul_ge : d * ((a + c) / d + 1) ≤ d * ((a + b) / d) :=
      Nat.mul_le_mul_left d (by omega)
    have hexp : d * ((a + c) / d + 1) = d * ((a + c) / d) + d := by ring
    omega

private lemma coprime_mod_iff {m : ℕ} (a : ℕ) :
    (a % m).Coprime m ↔ a.Coprime m := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec m a, Nat.gcd_comm]

private lemma crt_image_eq_product {K p : ℕ} (hK : 0 < K) (hp : 0 < p) (hcop : Nat.Coprime K p) :
    (range (K * p)).image (fun a => (a % K, a % p)) = range K ×ˢ range p ∧
      Set.InjOn (fun a => (a % K, a % p)) (range (K * p)) := by
  have hinj : Set.InjOn (fun a => (a % K, a % p)) (range (K * p)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    simp only [mem_coe, mem_range] at ha₁ ha₂
    have h1 := Prod.mk.inj heq
    by_contra hne
    let d : ℕ := if a₁ < a₂ then a₂ - a₁ else a₁ - a₂
    have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
    have hd_lt : d < K * p := by dsimp only [d]; split_ifs <;> omega
    have hdK : K ∣ d := by
      dsimp only [d]; split_ifs with h
      · have hA := (Nat.div_add_mod a₂ K).symm
        have hB := (Nat.div_add_mod a₁ K).symm
        exact ⟨a₂ / K - a₁ / K, by rw [Nat.mul_sub_left_distrib]; omega⟩
      · have hA := (Nat.div_add_mod a₁ K).symm
        have hB := (Nat.div_add_mod a₂ K).symm
        exact ⟨a₁ / K - a₂ / K, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have hdp : p ∣ d := by
      dsimp only [d]; split_ifs with h
      · have hA := (Nat.div_add_mod a₂ p).symm
        have hB := (Nat.div_add_mod a₁ p).symm
        exact ⟨a₂ / p - a₁ / p, by rw [Nat.mul_sub_left_distrib]; omega⟩
      · have hA := (Nat.div_add_mod a₁ p).symm
        have hB := (Nat.div_add_mod a₂ p).symm
        exact ⟨a₁ / p - a₂ / p, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have hdKp : K * p ∣ d := hcop.mul_dvd_of_dvd_of_dvd hdK hdp
    exact not_lt_of_ge (Nat.le_of_dvd hd_pos hdKp) hd_lt
  have hsub : (range (K * p)).image (fun a => (a % K, a % p)) ⊆ range K ×ˢ range p := by
    intro qr hqr
    obtain ⟨a, _, rfl⟩ := mem_image.mp hqr
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt a hK), mem_range.mpr (Nat.mod_lt a hp)⟩
  have hcard : (range K ×ˢ range p).card ≤ ((range (K * p)).image (fun a => (a % K, a % p))).card := by
    rw [card_image_of_injOn hinj, card_product, card_range, card_range, card_range]
  exact ⟨Finset.eq_of_subset_of_card_le hsub hcard, hinj⟩

private lemma coprime_mul_prod_prime_of_notMem {Q₀ : ℕ} {T : Finset ℕ} {p : ℕ}
    (hp_pr : p.Prime) (hp_ndvd : ¬ p ∣ Q₀) (hp_notMem : p ∉ T)
    (hT : ∀ q ∈ T, q.Prime) :
    Nat.Coprime (Q₀ * ∏ q ∈ T, q) p := by
  have hcopQ : Nat.Coprime Q₀ p := (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hcopT : Nat.Coprime (∏ q ∈ T, q) p := by
    refine (hp_pr.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    rw [Prime.dvd_finsetProd_iff hp_pr.prime] at hdvd
    obtain ⟨q, hqT, hpq⟩ := hdvd
    have hq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr (hT q hqT)).mp hpq
    exact hp_notMem (hq_eq ▸ hqT)
  exact hcopQ.mul_left hcopT

private lemma card_goldbach_coprime_lifts_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) (M : ℕ) :
    ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime ∧ ¬ q ∣ Q₀) →
      ((range (Q₀ * ∏ q ∈ T, q)).filter (fun a =>
        a.Coprime (Q₀ * ∏ q ∈ T, q) ∧
          (modComplement (Q₀ * ∏ q ∈ T, q) M a).Coprime Q₀)).card =
        modGoldbachCoprimeCount Q₀ M * ∏ q ∈ T, (q - 1) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp [modGoldbachCoprimeCount]
  | @insert p T hp_not ih =>
    intro hT_all
    obtain ⟨hp_pr, hp_ndvd⟩ := hT_all p (mem_insert_self p T)
    have hT_sub : ∀ q ∈ T, q.Prime ∧ ¬ q ∣ Q₀ :=
      fun q hq => hT_all q (mem_insert_of_mem hq)
    let K : ℕ := Q₀ * ∏ q ∈ T, q
    have hK_pos : 0 < K := by
      dsimp only [K]
      exact mul_pos (by omega) (Finset.prod_pos fun q hq => (hT_sub q hq).1.pos)
    have hcop_Kp : Nat.Coprime K p :=
      coprime_mul_prod_prime_of_notMem hp_pr hp_ndvd hp_not (fun q hq => (hT_sub q hq).1)
    have hprod_eq : Q₀ * ∏ q ∈ insert p T, q = K * p := by
      rw [prod_insert hp_not]; dsimp only [K]; ring
    rw [hprod_eq, prod_insert hp_not]
    obtain ⟨himg, hinj⟩ := crt_image_eq_product hK_pos hp_pr.pos hcop_Kp
    have hQdvd_K : Q₀ ∣ K := dvd_mul_right Q₀ _
    have hQdvd_Kp : Q₀ ∣ K * p := hQdvd_K.trans (dvd_mul_right K p)
    have hQ0 : 0 < Q₀ := by omega
    have hKp_pos : 0 < K * p := mul_pos hK_pos hp_pr.pos
    have hpred : ∀ a : ℕ,
        (a.Coprime (K * p) ∧ (modComplement (K * p) M a).Coprime Q₀) ↔
          ((a % K).Coprime K ∧ (modComplement K M (a % K)).Coprime Q₀) ∧ (a % p).Coprime p := by
      intro a
      rw [Nat.coprime_mul_iff_right, ← coprime_mod_iff a (m := K), ← coprime_mod_iff a (m := p),
        ← coprime_mod_iff (modComplement (K * p) M a) (m := Q₀),
        modComplement_mod_of_dvd hKp_pos hQ0 hQdvd_Kp M a]
      have hmodK : modComplement Q₀ M a = (modComplement K M (a % K)) % Q₀ := by
        rw [modComplement_mod_of_dvd hK_pos hQ0 hQdvd_K M (a % K)]
        unfold modComplement
        rw [Nat.mod_mod_of_dvd a hQdvd_K]
      rw [hmodK, coprime_mod_iff (modComplement K M (a % K))]
      tauto
    calc
      ((range (K * p)).filter (fun a =>
          a.Coprime (K * p) ∧ (modComplement (K * p) M a).Coprime Q₀)).card
        = ∑ a ∈ range (K * p),
            (if ((a % K).Coprime K ∧ (modComplement K M (a % K)).Coprime Q₀) ∧
                (a % p).Coprime p then (1 : ℕ) else 0) := by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            congr 1; ext a; simp only [mem_filter, hpred a]
      _ = ∑ qr ∈ (range (K * p)).image (fun a => (a % K, a % p)),
            (if (qr.1.Coprime K ∧ (modComplement K M qr.1).Coprime Q₀) ∧
                qr.2.Coprime p then (1 : ℕ) else 0) :=
            (Finset.sum_image (f := fun qr : ℕ × ℕ =>
              if (qr.1.Coprime K ∧ (modComplement K M qr.1).Coprime Q₀) ∧
                  qr.2.Coprime p then (1 : ℕ) else 0) hinj).symm
      _ = (((range K).filter (fun b => b.Coprime K ∧ (modComplement K M b).Coprime Q₀)).card) *
            (((range p).filter (fun r => r.Coprime p)).card) := by
            rw [himg, ← sum_filter, sum_const, smul_eq_mul, mul_one]
            have hprod_f :
                (range K ×ˢ range p).filter (fun qr : ℕ × ℕ =>
                  (qr.1.Coprime K ∧ (modComplement K M qr.1).Coprime Q₀) ∧ qr.2.Coprime p) =
                ((range K).filter (fun b => b.Coprime K ∧ (modComplement K M b).Coprime Q₀)) ×ˢ
                  ((range p).filter (fun r => r.Coprime p)) := by
              ext ⟨b, r⟩
              simp only [mem_filter, mem_product]
              tauto
            rw [hprod_f, card_product]
      _ = modGoldbachCoprimeCount Q₀ M * ((p - 1) * ∏ q ∈ T, (q - 1)) := by
            have hp_card : ((range p).filter (fun r => r.Coprime p)).card = p - 1 := by
              have ht := Nat.totient_prime hp_pr
              rw [Nat.totient] at ht
              have hc : (range p).filter (fun r => r.Coprime p) = (range p).filter p.Coprime := by
                ext r; simp only [mem_filter, Nat.coprime_comm]
              rw [hc, ht]
            rw [ih hT_sub, hp_card]
            ring

private lemma card_prime_modComplement_zero_eq {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ((range p).filter (fun r => r.Coprime p ∧ modComplement p M r = 0)).card =
      if p ∣ M then 0 else 1 := by
  have hp0 : 0 < p := hp.pos
  by_cases hdvd : p ∣ M
  · rw [if_pos hdvd]
    have hM0 : M % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hemp : (range p).filter (fun r => r.Coprime p ∧ modComplement p M r = 0) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun r hr => ?_
      obtain ⟨hr_lt, hr_cop, hmc0⟩ := mem_filter.mp hr
      have hlt := mem_range.mp hr_lt
      have hadd := add_modComplement_mod hp0 M r
      rw [hmc0, add_zero, Nat.mod_eq_of_lt hlt, hM0] at hadd
      rw [hadd, Nat.coprime_zero_left] at hr_cop
      exact hp.ne_one hr_cop
    rw [hemp, card_empty]
  · rw [if_neg hdvd]
    have hM_ne : M % p ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hM_lt : M % p < p := Nat.mod_lt M hp0
    have hsing :
        (range p).filter (fun r => r.Coprime p ∧ modComplement p M r = 0) = {M % p} := by
      ext r
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hlt, _, hmc0⟩
        have hadd := add_modComplement_mod hp0 M r
        rw [hmc0, add_zero, Nat.mod_eq_of_lt hlt] at hadd
        exact hadd
      · rintro rfl
        have hcop : (M % p).Coprime p := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).symm
          intro hpdvd
          exact not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hM_ne) hpdvd) hM_lt
        have hmc : modComplement p M (M % p) = 0 := by
          unfold modComplement
          rw [Nat.mod_eq_of_lt hM_lt]
          have hsum : M + (p - M % p) = p * (M / p + 1) := by
            have hd := (Nat.div_add_mod M p).symm
            have hexp : p * (M / p + 1) = p * (M / p) + p := by ring
            omega
          rw [hsum, Nat.mul_mod_right]
        exact ⟨hM_lt, hcop, hmc⟩
    rw [hsing, card_singleton]

/-- **Exact Goldbach-pair periodic density of `primorialTypeIMinorant` (`Q₀ ≥ 1`):**
summing `W_{Q₀, S}(modComplement (Q₀ P_S) M a)` over coprime summands `a ∈ range (Q₀ P_S)` evaluates
to `J_{Q₀}(M) (∏_{p ∈ S} (p - 1)) (1 - ∑_{p ∈ S, ¬ p ∣ M} 1 / (p - 1))`. -/
theorem sum_goldbach_primorialTypeIMinorant_period_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) (M : ℕ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) :
    ∑ a ∈ (range (Q₀ * ∏ p ∈ S, p)).filter (fun a => a.Coprime (Q₀ * ∏ p ∈ S, p)),
        primorialTypeIMinorant Q₀ S (modComplement (Q₀ * ∏ p ∈ S, p) M a) =
      (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ p ∈ S, ((p : ℝ) - 1)) *
        (1 - ∑ p ∈ S.filter (fun p => ¬ p ∣ M), (1 / ((p : ℝ) - 1))) := by
  let P_S : ℕ := ∏ p ∈ S, p
  let N : ℕ := Q₀ * P_S
  have hQ0 : 0 < Q₀ := by omega
  have hPS_pos : 0 < P_S := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hN_pos : 0 < N := mul_pos hQ0 hPS_pos
  change ∑ a ∈ (range N).filter (fun a => a.Coprime N),
      primorialTypeIMinorant Q₀ S (modComplement N M a) = _
  unfold primorialTypeIMinorant
  rw [← sum_filter, filter_filter]
  let G := (range N).filter (fun a => a.Coprime N ∧ (modComplement N M a).Coprime Q₀)
  have hcard_rewrite : ∀ a ∈ G,
      (1 : ℝ) - ((S.filter (fun p => p ∣ modComplement N M a)).card : ℝ) =
        (1 : ℝ) - ∑ p ∈ S, (if p ∣ modComplement N M a then (1 : ℝ) else 0) := by
    intro a _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl hcard_rewrite, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
  have hG_card :
      (G.card : ℝ) = (modGoldbachCoprimeCount Q₀ M : ℝ) * ∏ p ∈ S, ((p : ℝ) - 1) := by
    have hc := card_goldbach_coprime_lifts_eq hQ₀ M S hS
    have hcast :
        ((modGoldbachCoprimeCount Q₀ M * ∏ q ∈ S, (q - 1) : ℕ) : ℝ) =
          (modGoldbachCoprimeCount Q₀ M : ℝ) * ∏ p ∈ S, ((p : ℝ) - 1) := by
      push_cast
      congr 1
      refine prod_congr rfl fun p hp => ?_
      simpa only [Nat.cast_one] using Nat.cast_sub (hS p hp).1.one_lt.le
    change (G.card : ℝ) = _
    rw [hc, hcast]
  have hp_each : ∀ p₀ ∈ S,
      ∑ a ∈ G, (if p₀ ∣ modComplement N M a then (1 : ℝ) else 0) =
        if p₀ ∣ M then 0
        else (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ p ∈ S, ((p : ℝ) - 1)) *
          (1 / ((p₀ : ℝ) - 1)) := by
    intro p₀ hp₀
    obtain ⟨hp₀_pr, hp₀_ndvd⟩ := hS p₀ hp₀
    let T := S.erase p₀
    have hT_sub : ∀ q ∈ T, q.Prime ∧ ¬ q ∣ Q₀ :=
      fun q hq => hS q (mem_of_mem_erase hq)
    let K : ℕ := Q₀ * ∏ q ∈ T, q
    have hK_pos : 0 < K :=
      mul_pos hQ0 (Finset.prod_pos fun q hq => (hT_sub q hq).1.pos)
    have hcop_Kp₀ : Nat.Coprime K p₀ :=
      coprime_mul_prod_prime_of_notMem hp₀_pr hp₀_ndvd (notMem_erase p₀ S)
        (fun q hq => (hT_sub q hq).1)
    have hN_eq : N = K * p₀ := by
      dsimp only [N, P_S, K, T]
      have hsp : (∏ p ∈ S, p) = p₀ * ∏ q ∈ S.erase p₀, q := (Finset.mul_prod_erase S id hp₀).symm
      rw [hsp]; ring
    obtain ⟨himg, hinj⟩ := crt_image_eq_product hK_pos hp₀_pr.pos hcop_Kp₀
    have hQdvd_K : Q₀ ∣ K := dvd_mul_right Q₀ _
    have hQdvd_N : Q₀ ∣ N := dvd_mul_right Q₀ _
    have hp₀_dvd_N : p₀ ∣ N := ⟨K, by rw [hN_eq, mul_comm]⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
    have hpred : ∀ a : ℕ,
        ((a.Coprime N ∧ (modComplement N M a).Coprime Q₀) ∧ p₀ ∣ modComplement N M a) ↔
          ((a % K).Coprime K ∧ (modComplement K M (a % K)).Coprime Q₀) ∧
            ((a % p₀).Coprime p₀ ∧ modComplement p₀ M (a % p₀) = 0) := by
      intro a
      have hcopN : a.Coprime N ↔ (a % K).Coprime K ∧ (a % p₀).Coprime p₀ := by
        rw [hN_eq, Nat.coprime_mul_iff_right, ← coprime_mod_iff a (m := K),
          ← coprime_mod_iff a (m := p₀)]
      have hmcQ : (modComplement N M a).Coprime Q₀ ↔ (modComplement K M (a % K)).Coprime Q₀ := by
        rw [← coprime_mod_iff (modComplement N M a) (m := Q₀),
          modComplement_mod_of_dvd hN_pos hQ0 hQdvd_N M a]
        have hmodK : modComplement Q₀ M a = (modComplement K M (a % K)) % Q₀ := by
          rw [modComplement_mod_of_dvd hK_pos hQ0 hQdvd_K M (a % K)]
          unfold modComplement
          rw [Nat.mod_mod_of_dvd a hQdvd_K]
        rw [hmodK, coprime_mod_iff (modComplement K M (a % K))]
      have hmcp₀ : p₀ ∣ modComplement N M a ↔ modComplement p₀ M (a % p₀) = 0 := by
        rw [Nat.dvd_iff_mod_eq_zero, modComplement_mod_of_dvd hN_pos hp₀_pr.pos hp₀_dvd_N M a]
        unfold modComplement
        rw [Nat.mod_mod]
      rw [hcopN, hmcQ, hmcp₀]
      tauto
    have hcnt_nat :
        ((range N).filter (fun a =>
          (a.Coprime N ∧ (modComplement N M a).Coprime Q₀) ∧ p₀ ∣ modComplement N M a)).card =
          (modGoldbachCoprimeCount Q₀ M * ∏ q ∈ T, (q - 1)) *
            (if p₀ ∣ M then 0 else 1) := by
      calc
        ((range N).filter (fun a =>
            (a.Coprime N ∧ (modComplement N M a).Coprime Q₀) ∧ p₀ ∣ modComplement N M a)).card
          = ∑ a ∈ range (K * p₀),
              (if ((a % K).Coprime K ∧ (modComplement K M (a % K)).Coprime Q₀) ∧
                  ((a % p₀).Coprime p₀ ∧ modComplement p₀ M (a % p₀) = 0) then (1 : ℕ) else 0) := by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← hN_eq]
              congr 1; ext a; simp only [mem_filter, hpred a]
        _ = ∑ qr ∈ (range (K * p₀)).image (fun a => (a % K, a % p₀)),
              (if (qr.1.Coprime K ∧ (modComplement K M qr.1).Coprime Q₀) ∧
                  (qr.2.Coprime p₀ ∧ modComplement p₀ M qr.2 = 0) then (1 : ℕ) else 0) :=
              (Finset.sum_image (f := fun qr : ℕ × ℕ =>
                if (qr.1.Coprime K ∧ (modComplement K M qr.1).Coprime Q₀) ∧
                    (qr.2.Coprime p₀ ∧ modComplement p₀ M qr.2 = 0) then (1 : ℕ) else 0) hinj).symm
        _ = (((range K).filter (fun b => b.Coprime K ∧ (modComplement K M b).Coprime Q₀)).card) *
              (((range p₀).filter (fun r => r.Coprime p₀ ∧ modComplement p₀ M r = 0)).card) := by
              rw [himg, ← sum_filter, sum_const, smul_eq_mul, mul_one]
              have hprod_f :
                  (range K ×ˢ range p₀).filter (fun qr : ℕ × ℕ =>
                    (qr.1.Coprime K ∧ (modComplement K M qr.1).Coprime Q₀) ∧
                      (qr.2.Coprime p₀ ∧ modComplement p₀ M qr.2 = 0)) =
                  ((range K).filter (fun b => b.Coprime K ∧ (modComplement K M b).Coprime Q₀)) ×ˢ
                    ((range p₀).filter (fun r => r.Coprime p₀ ∧ modComplement p₀ M r = 0)) := by
                ext ⟨b, r⟩
                simp only [mem_filter, mem_product]
                tauto
              rw [hprod_f, card_product]
        _ = (modGoldbachCoprimeCount Q₀ M * ∏ q ∈ T, (q - 1)) * (if p₀ ∣ M then 0 else 1) := by
              rw [card_goldbach_coprime_lifts_eq hQ₀ M T hT_sub,
                card_prime_modComplement_zero_eq hp₀_pr M]
    change (((range N).filter (fun a =>
      (a.Coprime N ∧ (modComplement N M a).Coprime Q₀) ∧ p₀ ∣ modComplement N M a)).card : ℝ) = _
    rw [hcnt_nat]
    by_cases hdvdM : p₀ ∣ M
    · rw [if_pos hdvdM, if_pos hdvdM, mul_zero, Nat.cast_zero]
    · rw [if_neg hdvdM, if_neg hdvdM, mul_one]
      have hp₀_sub_ne : (p₀ : ℝ) - 1 ≠ 0 := by
        have h2 : (2 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_pr.two_le
        linarith
      have hT_cast : ((∏ q ∈ T, (q - 1) : ℕ) : ℝ) = ∏ q ∈ T, ((q : ℝ) - 1) := by
        push_cast
        refine prod_congr rfl fun q hq => ?_
        simpa only [Nat.cast_one] using Nat.cast_sub (hT_sub q hq).1.one_lt.le
      have hS_split :
          (∏ p ∈ S, ((p : ℝ) - 1)) = ((p₀ : ℝ) - 1) * ∏ q ∈ T, ((q : ℝ) - 1) :=
        (Finset.mul_prod_erase S (fun p => (p : ℝ) - 1) hp₀).symm
      rw [Nat.cast_mul, hT_cast, hS_split]
      calc
        (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ q ∈ T, ((q : ℝ) - 1))
          = (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ q ∈ T, ((q : ℝ) - 1)) *
              (((p₀ : ℝ) - 1) * (1 / ((p₀ : ℝ) - 1))) := by
              rw [mul_one_div_cancel hp₀_sub_ne, mul_one]
        _ = (modGoldbachCoprimeCount Q₀ M : ℝ) *
              (((p₀ : ℝ) - 1) * ∏ q ∈ T, ((q : ℝ) - 1)) * (1 / ((p₀ : ℝ) - 1)) := by ring
  rw [hG_card, sum_congr rfl hp_each]
  have hfilter_not :
      ∑ p₀ ∈ S,
          (if p₀ ∣ M then (0 : ℝ)
           else (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ p ∈ S, ((p : ℝ) - 1)) *
             (1 / ((p₀ : ℝ) - 1))) =
        (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ p ∈ S, ((p : ℝ) - 1)) *
          ∑ p₀ ∈ S.filter (fun p => ¬ p ∣ M), (1 / ((p₀ : ℝ) - 1)) := by
    have hite : ∀ p₀ ∈ S,
        (if p₀ ∣ M then (0 : ℝ)
         else (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ p ∈ S, ((p : ℝ) - 1)) *
           (1 / ((p₀ : ℝ) - 1))) =
        (if ¬ p₀ ∣ M then
           (modGoldbachCoprimeCount Q₀ M : ℝ) * (∏ p ∈ S, ((p : ℝ) - 1)) *
             (1 / ((p₀ : ℝ) - 1))
         else 0) := fun p₀ _ => by
      by_cases h : p₀ ∣ M <;> simp [h]
    rw [sum_congr rfl hite, ← sum_filter, ← mul_sum]
  rw [hfilter_not]
  ring

/-! ## §3. Sharp `O(1 / log z₀)` Mertens Shell Sandwich and the `D^(1 / e)` Sign-Flip Window -/

private lemma sum_shell_inv_eq_mertensS_sub {z₀ D : ℕ} (hle : z₀ ≤ D) :
    ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, (1 / (p : ℝ)) =
      RHTower.Sieve.mertensS D - RHTower.Sieve.mertensS z₀ := by
  unfold RHTower.Sieve.mertensS
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range]
  have hsub : (range (z₀ + 1)).filter Nat.Prime ⊆ (range (D + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpr, hpp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hpr; omega), hpp⟩
  have hsdiff :
      ((range (D + 1)).filter Nat.Prime) \ ((range (z₀ + 1)).filter Nat.Prime) =
        (Ioc z₀ D).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨⟨hD, hpr⟩, hnz⟩
      refine ⟨⟨?_, by omega⟩, hpr⟩
      by_contra hle_z
      exact hnz ⟨by omega, hpr⟩
    · rintro ⟨⟨hgt, hleD⟩, hpr⟩
      exact ⟨⟨by omega, hpr⟩, fun ⟨hlt, _⟩ => by omega⟩
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]

/-- **Sharp `O(1 / log z₀)` Mertens shell reciprocal sandwich (`2 ≤ z₀ ≤ D`):**
cancelling the Meissel–Mertens constant between `D` and `z₀` bounds `∑_{z₀ < p ≤ D} 1 / p` within
`[-(3 C₁ + 1) / log z₀, +3 C₁ / log z₀]` of `logLog D - logLog z₀`. -/
theorem mertens_shell_reciprocal_sandwich {z₀ D : ℕ} (hz₀ : 2 ≤ z₀) (hle : z₀ ≤ D) :
    RHTower.Sieve.logLog D - RHTower.Sieve.logLog z₀ -
        (3 * RHTower.Sieve.mertensFirstConst + 1) / Real.log (z₀ : ℝ) ≤
      ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, (1 / (p : ℝ)) ∧
    ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, (1 / (p : ℝ)) ≤
      RHTower.Sieve.logLog D - RHTower.Sieve.logLog z₀ +
        (3 * RHTower.Sieve.mertensFirstConst) / Real.log (z₀ : ℝ) := by
  have hD2 : 2 ≤ D := hz₀.trans hle
  have hlogz_pos : 0 < Real.log (z₀ : ℝ) := RHTower.Sieve.log_pos_of_two_le hz₀
  have hlogD_pos : 0 < Real.log (D : ℝ) := RHTower.Sieve.log_pos_of_two_le hD2
  have hlog_mono : Real.log (z₀ : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hle)
  have hC_nn : 0 ≤ RHTower.Sieve.mertensFirstConst := RHTower.Sieve.mertensFirstConst_nonneg
  rw [sum_shell_inv_eq_mertensS_sub hle, RHTower.Sieve.mertensS_eq_abel D,
    RHTower.Sieve.mertensS_eq_abel z₀]
  have hIco_split :
      (∑ i ∈ Ico 2 D, (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i) -
        (∑ i ∈ Ico 2 z₀, (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i) =
      ∑ i ∈ Ico z₀ D, (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i := by
    have hu := Finset.sum_Ico_consecutive
      (fun i : ℕ => (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i)
      hz₀ hle
    linarith
  have hdiff_eq :
      (RHTower.Sieve.mertensA D / Real.log D +
          ∑ i ∈ Ico 2 D, (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i) -
        (RHTower.Sieve.mertensA z₀ / Real.log z₀ +
          ∑ i ∈ Ico 2 z₀, (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i) =
      ((RHTower.Sieve.mertensA D - Real.log D) / Real.log D) -
        ((RHTower.Sieve.mertensA z₀ - Real.log z₀) / Real.log z₀) +
        (∑ i ∈ Ico z₀ D, (Real.log ((i : ℝ) + 1) - Real.log i) / Real.log ((i : ℝ) + 1)) +
        (∑ i ∈ Ico z₀ D,
          (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * (RHTower.Sieve.mertensA i - Real.log i)) := by
    have hlead :
        RHTower.Sieve.mertensA D / Real.log D - RHTower.Sieve.mertensA z₀ / Real.log z₀ =
          ((RHTower.Sieve.mertensA D - Real.log D) / Real.log D) -
            ((RHTower.Sieve.mertensA z₀ - Real.log z₀) / Real.log z₀) := by
      rw [sub_div, div_self hlogD_pos.ne', sub_div, div_self hlogz_pos.ne']
      ring
    have hmain_split :
        ∑ i ∈ Ico z₀ D, (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i =
          (∑ i ∈ Ico z₀ D, (Real.log ((i : ℝ) + 1) - Real.log i) / Real.log ((i : ℝ) + 1)) +
          (∑ i ∈ Ico z₀ D,
            (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * (RHTower.Sieve.mertensA i - Real.log i)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ i := hz₀.trans (mem_Ico.mp hi).1
      have hli : Real.log (i : ℝ) ≠ 0 := (RHTower.Sieve.log_pos_of_two_le hi2).ne'
      have hli1 : Real.log ((i : ℝ) + 1) ≠ 0 := by
        have hiR : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
        exact (Real.log_pos (by linarith)).ne'
      have hlog_term :
          (1 / Real.log (i : ℝ) - 1 / Real.log ((i : ℝ) + 1)) * Real.log (i : ℝ) =
            (Real.log ((i : ℝ) + 1) - Real.log (i : ℝ)) / Real.log ((i : ℝ) + 1) := by
        rw [sub_mul, one_div_mul_cancel hli, sub_div, div_self hli1]
        ring
      calc
        (1 / Real.log (i : ℝ) - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensA i
          = (1 / Real.log (i : ℝ) - 1 / Real.log ((i : ℝ) + 1)) * Real.log (i : ℝ) +
              (1 / Real.log (i : ℝ) - 1 / Real.log ((i : ℝ) + 1)) *
                (RHTower.Sieve.mertensA i - Real.log (i : ℝ)) := by ring
        _ = _ := by rw [hlog_term]
    linarith [hIco_split, hlead, hmain_split]
  rw [hdiff_eq]
  -- Bound the three `O(1 / log z₀)` error pieces.
  have herrD :
      |(RHTower.Sieve.mertensA D - Real.log D) / Real.log D| ≤
        RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) := by
    rw [abs_div, abs_of_pos hlogD_pos]
    calc
      |RHTower.Sieve.mertensA D - Real.log D| / Real.log D
        ≤ RHTower.Sieve.mertensFirstConst / Real.log D :=
          div_le_div_of_nonneg_right (RHTower.Sieve.abs_mertensA_sub_log_le (by omega)) hlogD_pos.le
      _ ≤ RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) := by
          rw [div_le_div_iff₀ hlogD_pos hlogz_pos]
          nlinarith [hlog_mono, hC_nn]
  have herrz :
      |(RHTower.Sieve.mertensA z₀ - Real.log z₀) / Real.log z₀| ≤
        RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) := by
    rw [abs_div, abs_of_pos hlogz_pos]
    exact div_le_div_of_nonneg_right (RHTower.Sieve.abs_mertensA_sub_log_le (by omega)) hlogz_pos.le
  have herr_sum :
      |∑ i ∈ Ico z₀ D,
          (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * (RHTower.Sieve.mertensA i - Real.log i)| ≤
        RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i ∈ Ico z₀ D,
        |(1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * (RHTower.Sieve.mertensA i - Real.log i)| ≤
          (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) * RHTower.Sieve.mertensFirstConst := by
      intro i hi
      have hi2 : 2 ≤ i := hz₀.trans (mem_Ico.mp hi).1
      have hw := RHTower.Sieve.inv_log_variation_nonneg hi2
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (RHTower.Sieve.abs_mertensA_sub_log_le (by omega)) hw
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
    have htele :
        ∑ i ∈ Ico z₀ D, (1 / Real.log i - 1 / Real.log ((i : ℝ) + 1)) =
          1 / Real.log (z₀ : ℝ) - 1 / Real.log (D : ℝ) := by
      have ht := RHTower.Sieve.sum_Ico_telescope (fun i : ℕ => -(1 / Real.log (i : ℝ))) hle
      have hcong : ∀ i ∈ Ico z₀ D,
          (-(1 / Real.log ((i + 1 : ℕ) : ℝ)) - -(1 / Real.log (i : ℝ))) =
            1 / Real.log (i : ℝ) - 1 / Real.log ((i : ℝ) + 1) := by
        intro i _
        have hc : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
        rw [hc]; ring
      rw [← sum_congr rfl hcong, ht]
      ring
    rw [htele]
    have hnnD : 0 ≤ 1 / Real.log (D : ℝ) := by positivity
    have hmul_le :
        (1 / Real.log (z₀ : ℝ) - 1 / Real.log (D : ℝ)) * RHTower.Sieve.mertensFirstConst ≤
          (1 / Real.log (z₀ : ℝ)) * RHTower.Sieve.mertensFirstConst :=
      mul_le_mul_of_nonneg_right (by linarith) hC_nn
    have hdiv_eq :
        (1 / Real.log (z₀ : ℝ)) * RHTower.Sieve.mertensFirstConst =
          RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) := by ring
    linarith [hnnD, hmul_le, hdiv_eq]
  -- Bound the main `logLog` telescoping sum on `Ico z₀ D`.
  have hmain_hi :
      ∑ i ∈ Ico z₀ D, (Real.log ((i : ℝ) + 1) - Real.log i) / Real.log ((i : ℝ) + 1) ≤
        RHTower.Sieve.logLog D - RHTower.Sieve.logLog z₀ := by
    have hterm : ∀ i ∈ Ico z₀ D,
        (Real.log ((i : ℝ) + 1) - Real.log i) / Real.log ((i : ℝ) + 1) ≤
          RHTower.Sieve.logLog (i + 1) - RHTower.Sieve.logLog i := by
      intro i hi
      have hi2 : 2 ≤ i := hz₀.trans (mem_Ico.mp hi).1
      have hlogi : 0 < Real.log (i : ℝ) := RHTower.Sieve.log_pos_of_two_le hi2
      have hmono : Real.log (i : ℝ) ≤ Real.log ((i : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      have hst := RHTower.Sieve.le_log_sub_log hlogi hmono
      unfold RHTower.Sieve.logLog
      rwa [hcast]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [RHTower.Sieve.sum_Ico_telescope RHTower.Sieve.logLog hle]
  have hmain_lo :
      RHTower.Sieve.logLog D - RHTower.Sieve.logLog z₀ - 1 / Real.log (z₀ : ℝ) ≤
        ∑ i ∈ Ico z₀ D, (Real.log ((i : ℝ) + 1) - Real.log i) / Real.log ((i : ℝ) + 1) := by
    have hterm : ∀ i ∈ Ico z₀ D,
        RHTower.Sieve.logLog (i + 2) - RHTower.Sieve.logLog (i + 1) ≤
          (Real.log ((i : ℝ) + 1) - Real.log i) / Real.log ((i : ℝ) + 1) := by
      intro i hi
      have hi2 : 2 ≤ i := hz₀.trans (mem_Ico.mp hi).1
      have hiR : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      have hlog1 : 0 < Real.log ((i : ℝ) + 1) := Real.log_pos (by linarith)
      have hmono : Real.log ((i : ℝ) + 1) ≤ Real.log ((i : ℝ) + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hstep := RHTower.Sieve.log_sub_log_le hlog1 hmono
      have hshift : Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1) ≤
          Real.log ((i : ℝ) + 1) - Real.log (i : ℝ) := by
        have hi0 : (0 : ℝ) < (i : ℝ) := by linarith
        have hratio : ((i : ℝ) + 2) / ((i : ℝ) + 1) ≤ ((i : ℝ) + 1) / (i : ℝ) := by
          have h1 : ((i : ℝ) + 2) / ((i : ℝ) + 1) = 1 + 1 / ((i : ℝ) + 1) := by
            have hne : (i : ℝ) + 1 ≠ 0 := by linarith
            rw [show (i : ℝ) + 2 = ((i : ℝ) + 1) + 1 by ring, add_div, div_self hne]
          have h2 : ((i : ℝ) + 1) / (i : ℝ) = 1 + 1 / (i : ℝ) := by
            rw [add_div, div_self hi0.ne']
          have h3 : 1 / ((i : ℝ) + 1) ≤ 1 / (i : ℝ) :=
            one_div_le_one_div_of_le hi0 (by linarith)
          linarith
        have hl := Real.log_le_log (by positivity) hratio
        rwa [Real.log_div (by linarith) (by linarith),
          Real.log_div (by linarith) (by linarith)] at hl
      have hcast1 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((i + 2 : ℕ) : ℝ) = (i : ℝ) + 2 := by push_cast; ring
      unfold RHTower.Sieve.logLog
      rw [hcast1, hcast2]
      exact hstep.trans (div_le_div_of_nonneg_right hshift hlog1.le)
    have htele :
        ∑ i ∈ Ico z₀ D, (RHTower.Sieve.logLog (i + 2) - RHTower.Sieve.logLog (i + 1)) =
          RHTower.Sieve.logLog (D + 1) - RHTower.Sieve.logLog (z₀ + 1) :=
      RHTower.Sieve.sum_Ico_telescope (fun i : ℕ => RHTower.Sieve.logLog (i + 1)) hle
    have hD_mono : RHTower.Sieve.logLog D ≤ RHTower.Sieve.logLog (D + 1) := by
      unfold RHTower.Sieve.logLog
      refine Real.log_le_log hlogD_pos (Real.log_le_log (by positivity) ?_)
      exact_mod_cast Nat.le_succ D
    have hz_step : RHTower.Sieve.logLog (z₀ + 1) - RHTower.Sieve.logLog z₀ ≤
        1 / Real.log (z₀ : ℝ) := by
      unfold RHTower.Sieve.logLog
      have hzR : (2 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
      have hcastz : ((z₀ + 1 : ℕ) : ℝ) = (z₀ : ℝ) + 1 := by push_cast; ring
      rw [hcastz]
      have hm1 : Real.log (z₀ : ℝ) ≤ Real.log ((z₀ : ℝ) + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have hs1 := RHTower.Sieve.log_sub_log_le hlogz_pos hm1
      have hs2 := RHTower.Sieve.log_sub_log_le (by linarith : (0 : ℝ) < (z₀ : ℝ))
        (by linarith : (z₀ : ℝ) ≤ (z₀ : ℝ) + 1)
      have hnum : Real.log ((z₀ : ℝ) + 1) - Real.log (z₀ : ℝ) ≤ 1 := by
        have h1 : (((z₀ : ℝ) + 1) - (z₀ : ℝ)) / (z₀ : ℝ) ≤ 1 := by
          rw [add_sub_cancel_left]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
        exact hs2.trans h1
      exact hs1.trans (div_le_div_of_nonneg_right hnum hlogz_pos.le)
    have hsum_ge := Finset.sum_le_sum hterm
    rw [htele] at hsum_ge
    linarith [hsum_ge, hD_mono, hz_step]
  have hd1 := abs_le.mp herrD
  have hz1 := abs_le.mp herrz
  have hs1 := abs_le.mp herr_sum
  have hcomb_lo :
      -((3 * RHTower.Sieve.mertensFirstConst + 1) / Real.log (z₀ : ℝ)) =
        -(RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ)) -
          (RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ)) -
          (RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ)) -
          1 / Real.log (z₀ : ℝ) := by
    rw [add_div, show 3 * RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) =
      3 * (RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ)) by ring]
    ring
  have hcomb_hi :
      (3 * RHTower.Sieve.mertensFirstConst) / Real.log (z₀ : ℝ) =
        RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) +
          RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) +
          RHTower.Sieve.mertensFirstConst / Real.log (z₀ : ℝ) := by ring
  constructor <;>
    linarith [hd1.1, hd1.2, hz1.1, hz1.2, hs1.1, hs1.2, hmain_lo, hmain_hi, hcomb_lo, hcomb_hi]

/-- **Sub-`D^(1 / e)` Mertens sign-flip collapse:**
whenever `1 + (3 C₁ + 1) / log z₀ < logLog D - logLog z₀` (including every Nyquist-admissible
primorial `Q₀ = ∏_{p ≤ z₀} p ≤ M` at `D = ⌊√M⌋`), `primorialTypeIMinorant Q₀ S_{z₀, D}` has strictly
negative periodic sum. -/
theorem primorialTypeIMinorant_period_neg_of_subthreshold {Q₀ z₀ D : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hz₀ : 2 ≤ z₀) (hle : z₀ ≤ D)
    (hndvd : ∀ p ∈ (Ioc z₀ D).filter Nat.Prime, ¬ p ∣ Q₀)
    (hsub :
      1 + (3 * RHTower.Sieve.mertensFirstConst + 1) / Real.log (z₀ : ℝ) <
        RHTower.Sieve.logLog D - RHTower.Sieve.logLog z₀) :
    ∑ n ∈ range (Q₀ * ∏ p ∈ (Ioc z₀ D).filter Nat.Prime, p),
        primorialTypeIMinorant Q₀ ((Ioc z₀ D).filter Nat.Prime) n < 0 := by
  let S := (Ioc z₀ D).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀ :=
    fun p hp => ⟨(mem_filter.mp hp).2, hndvd p hp⟩
  rw [sum_primorialTypeIMinorant_period_eq hQ₀ hS]
  have hφ_pos : (0 : ℝ) < (Q₀.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < Q₀)
  have hP_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_pos fun p hp => (hS p hp).1.pos)
  have hlo := (mertens_shell_reciprocal_sandwich hz₀ hle).1
  have hneg : 1 - ∑ p ∈ S, (1 / (p : ℝ)) < 0 := by
    dsimp only [S]
    linarith [hlo, hsub]
  exact mul_neg_of_pos_of_neg (mul_pos hφ_pos hP_pos) hneg

/-- **Super-`D^(1 / e)` sub-cubic Type-I positivity window:**
whenever `logLog D - logLog z₀ + 3 C₁ / log z₀ < 1` (roughness `z₀ > D^(1 / e + ε)`, strictly below
the cubic threshold `D^(2 / 3) ≍ M^(1 / 3)`), `primorialTypeIMinorant Q₀ S_{z₀, D}` has strictly
positive periodic sum. -/
theorem primorialTypeIMinorant_period_pos_of_superthreshold {Q₀ z₀ D : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hz₀ : 2 ≤ z₀) (hle : z₀ ≤ D)
    (hndvd : ∀ p ∈ (Ioc z₀ D).filter Nat.Prime, ¬ p ∣ Q₀)
    (hsup :
      RHTower.Sieve.logLog D - RHTower.Sieve.logLog z₀ +
        (3 * RHTower.Sieve.mertensFirstConst) / Real.log (z₀ : ℝ) < 1) :
    0 < ∑ n ∈ range (Q₀ * ∏ p ∈ (Ioc z₀ D).filter Nat.Prime, p),
        primorialTypeIMinorant Q₀ ((Ioc z₀ D).filter Nat.Prime) n := by
  let S := (Ioc z₀ D).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀ :=
    fun p hp => ⟨(mem_filter.mp hp).2, hndvd p hp⟩
  rw [sum_primorialTypeIMinorant_period_eq hQ₀ hS]
  have hφ_pos : (0 : ℝ) < (Q₀.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < Q₀)
  have hP_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_pos fun p hp => (hS p hp).1.pos)
  have hhi := (mertens_shell_reciprocal_sandwich hz₀ hle).2
  have hpos : 0 < 1 - ∑ p ∈ S, (1 / (p : ℝ)) := by
    dsimp only [S]
    linarith [hhi, hsup]
  exact mul_pos (mul_pos hφ_pos hP_pos) hpos

#print axioms fejerBilinearTorsionMajorArc_diag_eq
#print axioms fejerBilinearTorsionMajorArc_eq_congruent_fejer_sum
#print axioms im_fejerBilinearTorsionMajorArc_eq_zero
#print axioms fejerBilinearTorsionMajorArc_reflect_duality_eq
#print axioms fejerBilinearTorsionMajorArc_full_bandwidth_eq
#print axioms bilinear_fejer_buchstab_dilation_colinearity_collapse
#print axioms bilinear_fejer_buchstab_offTarget_sign_reversal
#print axioms dilation_majorant_sub_offTarget_implies_goldbach_pos
#print axioms sum_primorialTypeIMinorant_period_eq
#print axioms sum_goldbach_primorialTypeIMinorant_period_eq
#print axioms mertens_shell_reciprocal_sandwich
#print axioms primorialTypeIMinorant_period_neg_of_subthreshold
#print axioms primorialTypeIMinorant_period_pos_of_superthreshold

end
end GaloisForLFunctions.Goldbach.CircleMethod
