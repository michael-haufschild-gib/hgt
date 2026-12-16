import GaloisForLFunctions.goldbach.CircleMethod.TorsionFejerMajorantAndMinorantThreshold

/-!
# Exact `L ↔ R' - L` Torsion-Fejér Reflection Duality, Off-Target Fejér Parseval Identity, and the Sub-Parity Sieve Equivalence

Subtracting the non-negative congruent off-target Fejér remainder from `fejerTorsionMajorArc` on the
Nyquist-compressed circle `ℤ/(Q₀ R')ℤ` (`M - 1 ≤ Q₀ R'`) reveals an exact reflection symmetry
`L ↔ R' - L` that unifies the circle-method `50%` overlap threshold (`2 L > R'`) with the sieve
parity factor `2`:

1. **Off-target Fejér reflection invariance and exact torsion-Fejér reflection duality
   (`fejer_norm_sq_reflect_eq`, `fejerTorsionMajorArc_reflect_duality_eq`):**
   - For every `1 ≤ L < R'` and `0 < |k| < R'`, `∑_{j < R'} e(k j / R') = 0` forces
     `‖∑_{j < L} e(k j / R')‖² = ‖∑_{j < R' - L} e(k j / R')‖²`.
   - Consequently, for every `1 ≤ L < R'` and `M - 1 ≤ Q₀ R'`,
     `L² ℱ_{Q₀, R', L}(M; u) - (R' - L)² ℱ_{Q₀, R', R' - L}(M; u) = R' (2 L - R') G_u(M)`.
     Every overlapping Fejér integral (`L > R' / 2`) thus decomposes into its disjoint reflected
     counterpart (`R' - L < R' / 2`) plus `R' (2 L - R') G_u(M)`.

2. **Off-target Fejér Parseval identity, parity-factor-`2` disjoint barrier, and sub-parity bridge
   (`sum_fejer_kernel_full_eq`, `sum_fejer_kernel_off_zero_eq`,
   `disjoint_fejer_parity_sieve_deficit_nonpos`, `subparity_sieve_factor_pos_iff`,
   `subparity_offTarget_bound_implies_goldbach_pos`):**
   - Across `k ∈ Ico 1 R'`, `∑_{1 ≤ k < R'} L⁻² ‖∑_{j < L} e(k j / R')‖² = R' / L - 1`.
   - Whenever `2 * L ≤ R'` and `2 ≤ Csieve`, `R' / L - Csieve * (R' / L - 1) ≤ 2 - R' / L ≤ 0`,
     whereas `0 < R' / L - Csieve * (R' / L - 1) ↔ Csieve < R' / (R' - L)` (`→ 2` at `L = ⌊R' / 2⌋`),
     and any off-target congruent Fejér upper bound strictly below `(ℱ_{Q₀, R', L}(M; u)).re`
     directly forces `G_u(M) > 0`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Off-Target Fejér Norm-Squared Reflection Invariance and Torsion-Fejér Duality -/

/-- **Off-target Fejér norm-squared reflection invariance (`1 ≤ L < R'`, `0 < |k| < R'`):**
at every non-zero residue `k`, the truncated geometric sum of length `L` and its complementary length
`R' - L` have identical squared norm. -/
theorem fejer_norm_sq_reflect_eq {R' L : ℕ}
    (_hL : 1 ≤ L) (hLR' : L < R') {k : ℤ} (hk_ne : k ≠ 0) (hk_lt : |k| < (R' : ℤ)) :
    ‖∑ j ∈ range L, ex ((k : ℝ) * (j : ℝ) / (R' : ℝ))‖ ^ 2 =
      ‖∑ j ∈ range (R' - L), ex ((k : ℝ) * (j : ℝ) / (R' : ℝ))‖ ^ 2 := by
  have hR'0 : 0 < R' := by omega
  have htot : ∑ j ∈ range R', ex ((k : ℝ) * (j : ℝ) / (R' : ℝ)) = 0 := by
    rw [sum_ex_mul_div hR'0 hk_lt, if_neg hk_ne]
  have hpart : range R' = range L ∪ Ico L R' := by
    ext j
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range L) (Ico L R') := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have hlt := mem_range.mp h1
    have hge := (mem_Ico.mp h2).1
    omega
  rw [hpart, sum_union hdisj] at htot
  have htail :
      ∑ j ∈ Ico L R', ex ((k : ℝ) * (j : ℝ) / (R' : ℝ)) =
        ex ((k : ℝ) * (L : ℝ) / (R' : ℝ)) *
          ∑ t ∈ range (R' - L), ex ((k : ℝ) * (t : ℝ) / (R' : ℝ)) := by
    rw [mul_sum]
    refine sum_bij'
      (fun j _ => j - L)
      (fun t _ => L + t)
      (fun j hj => by
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
        exact mem_range.mpr (by omega))
      (fun t ht => by
        have hlt := mem_range.mp ht
        exact mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun j hj => by
        have hlo := (mem_Ico.mp hj).1
        omega)
      (fun t _ => by omega)
      (fun j hj => ?_)
    have hlo := (mem_Ico.mp hj).1
    rw [← ex_add]
    congr 1
    rw [Nat.cast_sub hlo]
    ring
  rw [htail] at htot
  have hneg_eq :
      ∑ j ∈ range L, ex ((k : ℝ) * (j : ℝ) / (R' : ℝ)) =
        -(ex ((k : ℝ) * (L : ℝ) / (R' : ℝ)) *
          ∑ t ∈ range (R' - L), ex ((k : ℝ) * (t : ℝ) / (R' : ℝ))) :=
    eq_neg_of_add_eq_zero_left htot
  rw [hneg_eq, norm_neg, norm_mul, norm_ex, one_mul]

/-- **Exact `L ↔ R' - L` torsion-Fejér reflection duality (`1 ≤ L < R'`, `M - 1 ≤ Q₀ * R'`):**
`L² ℱ_{Q₀, R', L}(M; u) - (R' - L)² ℱ_{Q₀, R', R' - L}(M; u) = R' (2 L - R') G_u(M)`. -/
theorem fejerTorsionMajorArc_reflect_duality_eq {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hL : 1 ≤ L) (hLR' : L < R') (hM : 2 ≤ M) (hnyq : M - 1 ≤ Q₀ * R')
    (u : ℕ → ℝ) :
    ((L : ℂ) ^ 2) * fejerTorsionMajorArc Q₀ R' L M u -
        ((((R' - L : ℕ) : ℂ)) ^ 2) * fejerTorsionMajorArc Q₀ R' (R' - L) M u =
      ((R' : ℂ) * (2 * (L : ℂ) - (R' : ℂ))) *
        ((∑ a ∈ Ico 1 M, u a * u (M - a) : ℝ) : ℂ) := by
  have hR' : 1 ≤ R' := by omega
  have hRL : 1 ≤ R' - L := by omega
  have hQ0 : 0 < Q₀ := by omega
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hLr_ne : (L : ℝ) ≠ 0 := by positivity
  have hRLr_ne : (((R' - L : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [fejer_torsion_majorArc_eq_congruent_fejer_sum hQ₀ hR' hL hM u,
    fejer_torsion_majorArc_eq_congruent_fejer_sum hQ₀ hR' hRL hM u]
  have hoff_eq :
      ∑ n₁ ∈ Ico 1 M,
        ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
          ‖∑ j ∈ range L,
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
              (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂) =
      ∑ n₁ ∈ Ico 1 M,
        ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
          ‖∑ j ∈ range (R' - L),
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
              (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂) := by
    refine sum_congr rfl fun n₁ hn₁ => sum_congr rfl fun n₂ hn₂ => ?_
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
    have hk_ne0 : k ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at hk; omega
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
  have hcancel_sq : ∀ {c x y : ℝ}, c ≠ 0 → c ^ 2 * ((1 / c ^ 2) * x * y) = x * y := by
    intro c x y hc
    have h1 : c ^ 2 * (1 / c ^ 2) = 1 := mul_one_div_cancel (pow_ne_zero 2 hc)
    calc
      c ^ 2 * ((1 / c ^ 2) * x * y) = (c ^ 2 * (1 / c ^ 2)) * x * y := by ring
      _ = x * y := by rw [h1, one_mul]
  have hscale_L :
      ((L : ℝ) ^ 2) *
          (∑ n₁ ∈ Ico 1 M,
            ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
              (1 / (L : ℝ) ^ 2) *
                ‖∑ j ∈ range L,
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                    (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂)) =
        ∑ n₁ ∈ Ico 1 M,
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
            ‖∑ j ∈ range L,
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂) := by
    rw [mul_sum]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n₂ _ => hcancel_sq hLr_ne
  have hscale_RL :
      ((((R' - L : ℕ) : ℝ)) ^ 2) *
          (∑ n₁ ∈ Ico 1 M,
            ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
              (1 / (((R' - L : ℕ) : ℝ)) ^ 2) *
                ‖∑ j ∈ range (R' - L),
                  ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                    (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂)) =
        ∑ n₁ ∈ Ico 1 M,
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
            ‖∑ j ∈ range (R' - L),
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂) := by
    rw [mul_sum]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n₂ _ => hcancel_sq hRLr_ne
  have hreal_id :
      ((L : ℝ) ^ 2) *
          ((∑ a ∈ Ico 1 M, u a * u (M - a)) +
            ∑ n₁ ∈ Ico 1 M,
              ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
                (1 / (L : ℝ) ^ 2) *
                  ‖∑ j ∈ range L,
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                      (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂)) -
        ((((R' - L : ℕ) : ℝ)) ^ 2) *
          ((∑ a ∈ Ico 1 M, u a * u (M - a)) +
            ∑ n₁ ∈ Ico 1 M,
              ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
                (1 / (((R' - L : ℕ) : ℝ)) ^ 2) *
                  ‖∑ j ∈ range (R' - L),
                    ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                      (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂)) =
        ((R' : ℝ) * (2 * (L : ℝ) - (R' : ℝ))) * (∑ a ∈ Ico 1 M, u a * u (M - a)) := by
    rw [mul_add, mul_add, hscale_L, hscale_RL, ← hoff_eq, Nat.cast_sub hLR'.le]
    ring
  have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal_id
  push_cast at hcast ⊢
  exact hcast

/-! ## §2. Off-Target Fejér Parseval Identity, Parity-Factor-`2` Barrier, and Sub-Parity Bridge -/

/-- **Full-circle Fejér Parseval identity (`1 ≤ L ≤ R'`):**
`∑_{k ∈ range R'} ‖∑_{j ∈ range L} e(k j / R')‖² = R' L`. -/
theorem sum_fejer_kernel_full_eq {R' L : ℕ} (hL : 1 ≤ L) (hLR' : L ≤ R') :
    ∑ k ∈ range R', ‖∑ j ∈ range L, ex ((k : ℝ) * (j : ℝ) / (R' : ℝ))‖ ^ 2 =
      (R' : ℝ) * (L : ℝ) := by
  have hR'0 : 0 < R' := by omega
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ k ∈ range R',
      ((‖∑ j ∈ range L, ex ((k : ℝ) * (j : ℝ) / (R' : ℝ))‖ : ℂ) ^ 2) =
        ∑ j₁ ∈ range L, ∑ j₂ ∈ range L,
          ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ)) := by
    intro k _
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun j₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j₂ _ => ?_
    rw [conj_ex, ← ex_add]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl hterm, sum_comm]
  have hcomm2 :
      (∑ j₁ ∈ range L, ∑ k ∈ range R', ∑ j₂ ∈ range L,
          ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ))) =
        ∑ j₁ ∈ range L, ∑ j₂ ∈ range L, ∑ k ∈ range R',
          ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ)) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hcomm2]
  have hrow : ∀ j₁ ∈ range L,
      ∑ j₂ ∈ range L, ∑ k ∈ range R',
          ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ)) =
        (R' : ℂ) := by
    intro j₁ hj₁
    have hj₁_lt := mem_range.mp hj₁
    have hcol : ∀ j₂ ∈ range L,
        ∑ k ∈ range R', ex ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (R' : ℝ)) =
          if j₂ = j₁ then (R' : ℂ) else 0 := by
      intro j₂ hj₂
      have hj₂_lt := mem_range.mp hj₂
      have hd : |((j₁ : ℤ) - (j₂ : ℤ))| < (R' : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      rw [sum_ex_mul_div hR'0 hd]
      by_cases heq : j₂ = j₁
      · have hz0 : ((j₁ : ℤ) - (j₂ : ℤ)) = 0 := by omega
        rw [if_pos hz0, if_pos heq]
      · have hzne : ((j₁ : ℤ) - (j₂ : ℤ)) ≠ 0 := by omega
        rw [if_neg hzne, if_neg heq]
    rw [sum_congr rfl hcol, sum_ite_eq' (range L) j₁, if_pos hj₁]
  rw [sum_congr rfl hrow, sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- **Exact off-target Fejér Parseval weight (`1 ≤ L ≤ R'`):**
`∑_{k ∈ Ico 1 R'} L⁻² ‖∑_{j ∈ range L} e(k j / R')‖² = R' / L - 1`. -/
theorem sum_fejer_kernel_off_zero_eq {R' L : ℕ} (hL : 1 ≤ L) (hLR' : L ≤ R') :
    ∑ k ∈ Ico 1 R',
        (1 / (L : ℝ) ^ 2) * ‖∑ j ∈ range L, ex ((k : ℝ) * (j : ℝ) / (R' : ℝ))‖ ^ 2 =
      (R' : ℝ) / (L : ℝ) - 1 := by
  have hLr : (L : ℝ) ≠ 0 := by positivity
  have hfull := sum_fejer_kernel_full_eq hL hLR'
  have hsplit : range R' = insert 0 (Ico 1 R') := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)] at hfull
  have hk0 : ‖∑ j ∈ range L, ex (((0 : ℕ) : ℝ) * (j : ℝ) / (R' : ℝ))‖ ^ 2 = (L : ℝ) ^ 2 := by
    simp only [Nat.cast_zero, zero_mul, zero_div, ex_zero, sum_const, card_range, nsmul_eq_mul,
      mul_one, Complex.norm_natCast]
  rw [hk0] at hfull
  rw [← mul_sum]
  have hrest :
      ∑ k ∈ Ico 1 R', ‖∑ j ∈ range L, ex ((k : ℝ) * (j : ℝ) / (R' : ℝ))‖ ^ 2 =
        (R' : ℝ) * (L : ℝ) - (L : ℝ) ^ 2 := by linarith
  rw [hrest]
  apply mul_right_cancel₀ (pow_ne_zero 2 hLr)
  have h1 : (1 / (L : ℝ) ^ 2) * (L : ℝ) ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 hLr)
  have hdiv : ((R' : ℝ) / (L : ℝ)) * (L : ℝ) = (R' : ℝ) := div_mul_cancel₀ _ hLr
  calc
    (1 / (L : ℝ) ^ 2) * ((R' : ℝ) * (L : ℝ) - (L : ℝ) ^ 2) * (L : ℝ) ^ 2
      = ((1 / (L : ℝ) ^ 2) * (L : ℝ) ^ 2) * ((R' : ℝ) * (L : ℝ) - (L : ℝ) ^ 2) := by ring
    _ = (R' : ℝ) * (L : ℝ) - (L : ℝ) ^ 2 := by rw [h1, one_mul]
    _ = (((R' : ℝ) / (L : ℝ)) * (L : ℝ)) * (L : ℝ) - (L : ℝ) ^ 2 := by rw [hdiv]
    _ = ((R' : ℝ) / (L : ℝ) - 1) * (L : ℝ) ^ 2 := by ring

/-- **Disjoint torsion-Fejér parity-factor-`2` collapse (`1 ≤ L`, `2 * L ≤ R'`, `2 ≤ Csieve`):**
subtracting `Csieve * (R' / L - 1)` from `R' / L` is bounded above by `2 - R' / L ≤ 0` across every
disjoint torsion bandwidth `2 * L ≤ R'`. -/
theorem disjoint_fejer_parity_sieve_deficit_nonpos {R' L : ℕ} {Csieve : ℝ}
    (hL : 1 ≤ L) (h2L : 2 * L ≤ R') (hC : 2 ≤ Csieve) :
    (R' : ℝ) / (L : ℝ) - Csieve * ((R' : ℝ) / (L : ℝ) - 1) ≤ 2 - (R' : ℝ) / (L : ℝ) ∧
      2 - (R' : ℝ) / (L : ℝ) ≤ 0 := by
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h2Lr : 2 * (L : ℝ) ≤ (R' : ℝ) := by exact_mod_cast h2L
  have hratio_ge2 : 2 ≤ (R' : ℝ) / (L : ℝ) := (le_div_iff₀ hLr_pos).mpr h2Lr
  have hsub_ge0 : 0 ≤ (R' : ℝ) / (L : ℝ) - 1 := by linarith [hratio_ge2]
  constructor
  · nlinarith [hratio_ge2, hsub_ge0, hC]
  · linarith [hratio_ge2]

/-- **Exact sub-parity sieve factor threshold (`1 ≤ L < R'`):**
`0 < R' / L - Csieve * (R' / L - 1)` holds if and only if `Csieve < R' / (R' - L)`. -/
theorem subparity_sieve_factor_pos_iff {R' L : ℕ} {Csieve : ℝ}
    (hL : 1 ≤ L) (hLR' : L < R') :
    0 < (R' : ℝ) / (L : ℝ) - Csieve * ((R' : ℝ) / (L : ℝ) - 1) ↔
      Csieve < (R' : ℝ) / ((R' : ℝ) - (L : ℝ)) := by
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hRL_pos : (0 : ℝ) < (R' : ℝ) - (L : ℝ) := by
    have hlt : (L : ℝ) < (R' : ℝ) := by exact_mod_cast hLR'
    linarith
  have hsub_eq : (R' : ℝ) / (L : ℝ) - 1 = ((R' : ℝ) - (L : ℝ)) / (L : ℝ) := by
    rw [sub_div, div_self hLr_pos.ne']
  rw [hsub_eq]
  constructor
  · intro hpos
    have hmul : Csieve * ((R' : ℝ) - (L : ℝ)) < (R' : ℝ) := by
      have h1 : Csieve * (((R' : ℝ) - (L : ℝ)) / (L : ℝ)) < (R' : ℝ) / (L : ℝ) := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hLr_pos
      rwa [mul_assoc, div_mul_cancel₀ _ hLr_pos.ne', div_mul_cancel₀ _ hLr_pos.ne'] at h2
    exact (lt_div_iff₀ hRL_pos).mpr hmul
  · intro hlt
    have hmul : Csieve * ((R' : ℝ) - (L : ℝ)) < (R' : ℝ) := (lt_div_iff₀ hRL_pos).mp hlt
    have hdiv := div_lt_div_of_pos_right hmul hLr_pos
    rw [mul_div_assoc] at hdiv
    linarith

/-- **Direct disjoint torsion-Fejér Goldbach positivity criterion:**
whenever the off-target congruent Fejér remainder is strictly dominated by
`(fejerTorsionMajorArc Q₀ R' L M u).re`, `∑_{1 ≤ a < M} u(a) u(M - a) > 0` follows unconditionally. -/
theorem subparity_offTarget_bound_implies_goldbach_pos {Q₀ R' L M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hL : 1 ≤ L) (hM : 2 ≤ M) {u : ℕ → ℝ}
    (hdom :
      ∑ n₁ ∈ Ico 1 M,
        ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀ ∧ n₁ + n₂ ≠ M),
          (1 / (L : ℝ) ^ 2) *
            ‖∑ j ∈ range L,
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (j : ℝ) /
                (((Q₀ * R' : ℕ) : ℝ)))‖ ^ 2 * (u n₁ * u n₂) <
        (fejerTorsionMajorArc Q₀ R' L M u).re) :
    0 < ∑ a ∈ Ico 1 M, u a * u (M - a) := by
  have hid := congrArg Complex.re
    (fejer_torsion_majorArc_eq_congruent_fejer_sum hQ₀ hR' hL hM u)
  rw [Complex.ofReal_re] at hid
  linarith

#print axioms fejer_norm_sq_reflect_eq
#print axioms fejerTorsionMajorArc_reflect_duality_eq
#print axioms sum_fejer_kernel_full_eq
#print axioms sum_fejer_kernel_off_zero_eq
#print axioms disjoint_fejer_parity_sieve_deficit_nonpos
#print axioms subparity_sieve_factor_pos_iff
#print axioms subparity_offTarget_bound_implies_goldbach_pos

end
end GaloisForLFunctions.Goldbach.CircleMethod
