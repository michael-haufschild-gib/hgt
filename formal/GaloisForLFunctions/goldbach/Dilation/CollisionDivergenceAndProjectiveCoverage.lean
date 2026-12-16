import GaloisForLFunctions.RHTower.MertensSecondRealVariable
import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic
import GaloisForLFunctions.goldbach.BalancedProductCollisions
import GaloisForLFunctions.goldbach.ProductResidueProfile
import GaloisForLFunctions.goldbach.ProjectiveIntegralReturns

/-!
# Compensated Product-Smoothing Divergence, Subpower Divisor Bound, and Vanishing Projective Coverage

This module formalizes the remaining asymptotic obstruction theorems for balanced product
smoothing after residue-profile compensation and for fixed-family projective parity transport:

1. **Prime-harmonic zero-shift collision growth and compensated product-smoothing divergence**
   (`balancedProductCollisionCount_zero_ge_primeHarmonic`, `sum_Ico_reciprocalDivisors_le_two_mul`,
   `sum_balancedProductSmoothingRow_sq_ge`, `compensatedProductSmoothing_energy_ge`,
   `tendsto_compensatedProductSmoothing_div_sq_atTop`):
   - `C_X(0) ≥ (X^2 / 32) ∑_{11 ≤ p ≤ X / 8, p prime} 1 / p`;
   - for `4 ≤ q h` (`X = q k`, `L = balancedProductSmoothingWidth q h k`), subtracting the full
     periodic residue-fibre projection leaves
     `‖(1 - P_q)(d_X - A_H d_X)‖^2 ≥ C_X(0) / 2 - (16 + E_q / (4 q^3)) X^2`,
     whose ratio to `X^2` diverges to `+∞` as `k → ∞` along any window sequence `4 ≤ q h_k`.

2. **Uniform subpower divisor bound and vanishing fixed-family projective coverage**
   (`exists_divisors_card_le_rpow`, `tendsto_projectiveFamily_coverage_ratio_zero`):
   - for every `η > 0`, `∃ C_η > 0` such that `∀ r ≥ 1, τ(r) ≤ C_η r^η`;
   - on rectangles `#S_T, #U_T ≥ T^δ` (`δ > 0`), any polylogarithmic family `#I_T ≤ (1 + log T)^K`
     of nonsingular non-diagonal projective transformations with `|det| ≤ T^A` covers `o(#S_T #U_T)`
     lattice pairs as `T → ∞`.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset Filter
open scoped BigOperators Classical Topology
open GaloisForLFunctions.Goldbach

noncomputable section
set_option autoImplicit false

/-! ## §1. Prime-Harmonic Equal-Product Collisions and Compensated Smoothing Divergence -/

/-- **Prime-Harmonic Lower Bound on Equal-Product Balanced Collisions (`C_X(0)`):**
for every `X : ℕ`,
`(X^2 / 32) ∑_{11 ≤ p ≤ X / 8, p prime} 1 / p ≤ balancedProductCollisionCount X 0`. -/
theorem balancedProductCollisionCount_zero_ge_primeHarmonic (X : ℕ) :
    ((X : ℝ) ^ 2 / 32) *
        (∑ p ∈ (Finset.Icc 11 (X / 8)).filter Nat.Prime, 1 / (p : ℝ)) ≤
      (balancedProductCollisionCount X 0 : ℝ) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX_pos
  · simp
  let I : Finset ℕ := Finset.Ioc X (2 * X)
  let Uquad : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter (fun q => q.1.1 * q.2.1 = q.1.2 * q.2.2)
  have hU_le_C0 : Uquad.card ≤ balancedProductCollisionCount X 0 := by
    have hC0_eq :
        balancedProductCollisionCount X 0 =
          (((Finset.univ : Finset (Fin X × Fin X)) ×ˢ
            (Finset.univ : Finset (Fin X × Fin X))).filter
            (fun q : (Fin X × Fin X) × (Fin X × Fin X) =>
              balancedIntervalValue q.1.1 * balancedIntervalValue q.2.1 =
                balancedIntervalValue q.1.2 * balancedIntervalValue q.2.2)).card := by
      unfold balancedProductCollisionCount balancedProductCollisionFiber
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Nat.add_zero]
    rw [hC0_eq]
    let toFin : ℕ → Fin X := fun y =>
      if h : X < y ∧ y ≤ 2 * X then ⟨y - X - 1, by omega⟩ else ⟨0, hX_pos⟩
    have hval_toFin : ∀ {y : ℕ}, y ∈ I → balancedIntervalValue (toFin y) = y := by
      intro y hy
      rcases Finset.mem_Ioc.mp hy with ⟨h1, h2⟩
      dsimp only [toFin]
      rw [dif_pos ⟨h1, h2⟩]
      unfold balancedIntervalValue
      dsimp only
      omega
    refine Finset.card_le_card_of_injOn
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((toFin q.1.1, toFin q.1.2), (toFin q.2.1, toFin q.2.2))) ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hmul⟩
      rcases Finset.mem_product.mp hqI with ⟨hq1, hq2⟩
      rcases Finset.mem_product.mp hq1 with ⟨hm1, hm2⟩
      rcases Finset.mem_product.mp hq2 with ⟨hn1, hn2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_toFin hm1, hval_toFin hn1, hval_toFin hm2, hval_toFin hn2]
      exact hmul
    · intro q₁ hq₁ q₂ hq₂ heq
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1 with ⟨⟨hm₁1, hm₁2⟩, ⟨hn₁1, hn₁2⟩⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1 with ⟨⟨hm₂1, hm₂2⟩, ⟨hn₂1, hn₂2⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
      have v1 : q₁.1.1 = q₂.1.1 := by
        rw [← hval_toFin hm₁1, ← hval_toFin hm₂1, e1]
      have v2 : q₁.1.2 = q₂.1.2 := by
        rw [← hval_toFin hm₁2, ← hval_toFin hm₂2, e2]
      have v3 : q₁.2.1 = q₂.2.1 := by
        rw [← hval_toFin hn₁1, ← hval_toFin hn₂1, e3]
      have v4 : q₁.2.2 = q₂.2.2 := by
        rw [← hval_toFin hn₁2, ← hval_toFin hn₂2, e4]
      exact Prod.ext (Prod.ext v1 v2) (Prod.ext v3 v4)
  let Pset : Finset ℕ := (Finset.Icc 11 (X / 8)).filter Nat.Prime
  let Bset : ℕ → Finset ℕ := fun p => Finset.Ico ((3 * p + 3) / 4) p
  let Gset : ℕ → ℕ → Finset ℕ := fun p b => Finset.Ioc (X / b) (2 * X / p)
  let Param : Finset ((p : ℕ) × (b : ℕ) × (ℕ × ℕ)) :=
    Pset.sigma (fun p => (Bset p).sigma (fun b => Gset p b ×ˢ Gset p b))
  have hParam_le_U : Param.card ≤ Uquad.card := by
    refine Finset.card_le_card_of_injOn
      (fun x : (p : ℕ) × (b : ℕ) × (ℕ × ℕ) =>
        ((x.2.2.1 * x.1, x.2.2.1 * x.2.1), (x.2.1 * x.2.2.2, x.1 * x.2.2.2))) ?_ ?_
    · intro x hx
      rcases x with ⟨p, b, g, t⟩
      rcases Finset.mem_sigma.mp hx with ⟨hpP, hrest⟩
      rcases Finset.mem_sigma.mp hrest with ⟨hbB, hgt⟩
      rcases Finset.mem_product.mp hgt with ⟨hgG, htG⟩
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpP).2
      have hp11 : 11 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
      rcases Finset.mem_Ico.mp hbB with ⟨hb_lo, hb_lt⟩
      have hb_pos : 0 < b := by omega
      rcases Finset.mem_Ioc.mp hgG with ⟨hg_lo, hg_hi⟩
      rcases Finset.mem_Ioc.mp htG with ⟨ht_lo, ht_hi⟩
      have hgb_gt : X < g * b := by
        rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hb_pos).mp hg_lo
      have hgp_le : g * p ≤ 2 * X := (Nat.le_div_iff_mul_le hp_pr.pos).mp hg_hi
      have hgp_gt : X < g * p := lt_of_lt_of_le hgb_gt (Nat.mul_le_mul_left g hb_lt.le)
      have hgb_le : g * b ≤ 2 * X := (Nat.mul_le_mul_left g hb_lt.le).trans hgp_le
      have hbt_gt : X < b * t := by
        rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hb_pos).mp ht_lo
      have hpt_le : p * t ≤ 2 * X := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp_pr.pos).mp ht_hi
      have hpt_gt : X < p * t := lt_of_lt_of_le hbt_gt (Nat.mul_le_mul_right t hb_lt.le)
      have hbt_le : b * t ≤ 2 * X := (Nat.mul_le_mul_right t hb_lt.le).trans hpt_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hgp_gt, hgp_le⟩,
          Finset.mem_Ioc.mpr ⟨hgb_gt, hgb_le⟩⟩,
         Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hbt_gt, hbt_le⟩,
          Finset.mem_Ioc.mpr ⟨hpt_gt, hpt_le⟩⟩⟩, by ring⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨p₁, b₁, g₁, t₁⟩
      rcases x₂ with ⟨p₂, b₂, g₂, t₂⟩
      rcases Finset.mem_sigma.mp hx₁ with ⟨hp₁P, hrest₁⟩
      rcases Finset.mem_sigma.mp hrest₁ with ⟨hb₁B, hgt₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hp₂P, hrest₂⟩
      rcases Finset.mem_sigma.mp hrest₂ with ⟨hb₂B, _⟩
      have hp₁_pr : p₁.Prime := (Finset.mem_filter.mp hp₁P).2
      have hp₂_pr : p₂.Prime := (Finset.mem_filter.mp hp₂P).2
      have hp₁11 : 11 ≤ p₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁P).1).1
      have hp₂11 : 11 ≤ p₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂P).1).1
      rcases Finset.mem_Ico.mp hb₁B with ⟨hb₁_lo, hb₁_lt⟩
      rcases Finset.mem_Ico.mp hb₂B with ⟨hb₂_lo, hb₂_lt⟩
      have hb₁_pos : 0 < b₁ := by omega
      have hb₂_pos : 0 < b₂ := by omega
      have hg₁_pos : 0 < g₁ :=
        lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_product.mp hgt₁).1).1
      have hcop₁ : Nat.Coprime p₁ b₁ :=
        hp₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb₁_pos hb₁_lt)
      have hcop₂ : Nat.Coprime p₂ b₂ :=
        hp₂_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb₂_pos hb₂_lt)
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨e_gp, e_gb⟩, ⟨_, e_pt⟩⟩
      have hg_eq : g₁ = g₂ := by
        have h1 : Nat.gcd (g₁ * p₁) (g₁ * b₁) = g₁ := by
          rw [Nat.gcd_mul_left, hcop₁, mul_one]
        have h2 : Nat.gcd (g₂ * p₂) (g₂ * b₂) = g₂ := by
          rw [Nat.gcd_mul_left, hcop₂, mul_one]
        rw [← h1, e_gp, e_gb, h2]
      subst hg_eq
      have hp_eq : p₁ = p₂ := Nat.mul_left_cancel hg₁_pos e_gp
      have hb_eq : b₁ = b₂ := Nat.mul_left_cancel hg₁_pos e_gb
      subst hp_eq hb_eq
      have ht_eq : t₁ = t₂ := Nat.mul_left_cancel hp₁_pr.pos e_pt
      subst ht_eq
      rfl
  have hParam_real :
      ((X : ℝ) ^ 2 / 32) * (∑ p ∈ Pset, 1 / (p : ℝ)) ≤ (Param.card : ℝ) := by
    have hcard_eq :
        (Param.card : ℝ) =
          ∑ p ∈ Pset, ∑ b ∈ Bset p, ((Gset p b).card : ℝ) ^ 2 := by
      dsimp only [Param]
      simp only [Finset.card_sigma, Finset.card_product, Nat.cast_sum, Nat.cast_mul, sq]
    rw [hcard_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hpP => ?_
    rcases Finset.mem_filter.mp hpP with ⟨hpI, hp_pr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hp11, hp_le⟩
    have h8p_le_X : 8 * p ≤ X := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by norm_num)).mp hp_le
    have hp_pos_r : 0 < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hG_ge : ∀ b ∈ Bset p, (X : ℝ) / (2 * (p : ℝ)) ≤ ((Gset p b).card : ℝ) := by
      intro b hbB
      rcases Finset.mem_Ico.mp hbB with ⟨hb_lo, hb_lt⟩
      have hb_pos : 0 < b := by omega
      have h3p_4b : 3 * p ≤ 4 * b := by omega
      have hdiv_p := (Nat.div_add_mod (2 * X) p).symm
      have hmod_p : (2 * X) % p < p := Nat.mod_lt (2 * X) hp_pr.pos
      have hdiv_b : b * (X / b) ≤ X := Nat.mul_div_le X b
      have h3p_xb : 3 * p * (X / b) ≤ 4 * X := by
        calc
          3 * p * (X / b) ≤ (4 * b) * (X / b) := Nat.mul_le_mul_right _ h3p_4b
          _ = 4 * (b * (X / b)) := by ring
          _ ≤ 4 * X := Nat.mul_le_mul_left 4 hdiv_b
      have h6p_2x : 12 * X - 6 * p + 6 ≤ 6 * p * (2 * X / p) := by
        have h1 : 2 * X + 1 ≤ p * (2 * X / p) + p := by omega
        have h2 := Nat.mul_le_mul_left 6 h1
        omega
      have h_le_div : X / b ≤ 2 * X / p := by
        have h1 : 6 * p * (X / b) ≤ 8 * X := by linarith
        have h2 : 8 * X < 6 * p * (2 * X / p) := by omega
        exact le_of_lt ((Nat.mul_lt_mul_left (by omega : 0 < 6 * p)).mp (lt_of_le_of_lt h1 h2))
      have h2p_diff : X ≤ 2 * p * (2 * X / p - X / b) := by
        have hsub : 6 * p * (2 * X / p - X / b) = 6 * p * (2 * X / p) - 6 * p * (X / b) :=
          Nat.mul_sub_left_distrib (6 * p) (2 * X / p) (X / b)
        have h3X : 3 * X ≤ 6 * p * (2 * X / p - X / b) := by omega
        have hfac : 6 * p * (2 * X / p - X / b) = 3 * (2 * p * (2 * X / p - X / b)) := by ring
        omega
      dsimp only [Gset]
      rw [Nat.card_Ioc, div_le_iff₀ (by positivity : 0 < 2 * (p : ℝ)),
        mul_comm (((2 * X / p - X / b : ℕ) : ℝ))]
      exact_mod_cast h2p_diff
    have hB_ge : (p : ℝ) / 8 ≤ ((Bset p).card : ℝ) := by
      dsimp only [Bset]
      rw [Nat.card_Ico, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have hnat : p ≤ 8 * (p - (3 * p + 3) / 4) := by omega
      have hcast : (p : ℝ) ≤ 8 * ((p - (3 * p + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    calc
      ((X : ℝ) ^ 2 / 32) * (1 / (p : ℝ))
        = ((p : ℝ) / 8) * ((X : ℝ) / (2 * (p : ℝ))) ^ 2 := by
            field_simp [hp_pos_r.ne']; ring
      _ ≤ ((Bset p).card : ℝ) * ((X : ℝ) / (2 * (p : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hB_ge (sq_nonneg _)
      _ = ∑ _b ∈ Bset p, ((X : ℝ) / (2 * (p : ℝ))) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Bset p, ((Gset p b).card : ℝ) ^ 2 :=
          Finset.sum_le_sum fun b hb => pow_le_pow_left₀ (by positivity) (hG_ge b hb) 2
  exact hParam_real.trans (by exact_mod_cast (hParam_le_U.trans hU_le_C0))

/-- **Reciprocal-Divisor Window Average Bound:** for every `H ≥ 1`,
`∑_{1 ≤ j < H} ∑_{g ∣ j} 1 / g ≤ 2 H`. -/
theorem sum_Ico_reciprocalDivisors_le_two_mul {H : ℕ} (hH : 1 ≤ H) :
    (∑ j ∈ Finset.Ico 1 H, ∑ g ∈ j.divisors, 1 / (g : ℝ)) ≤ 2 * (H : ℝ) := by
  rcases eq_or_lt_of_le hH with rfl | hH_gt1
  · simp
  let M : ℕ := H - 1
  have hM1 : 1 ≤ M := by omega
  have hIco_eq : Finset.Ico 1 H = Finset.Icc 1 M := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq]
  have hdiv_eq : ∀ j ∈ Finset.Icc 1 M,
      (∑ g ∈ j.divisors, 1 / (g : ℝ)) =
        ∑ g ∈ Finset.Icc 1 M, if g ∣ j then 1 / (g : ℝ) else 0 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
    rw [← Finset.sum_filter]
    have hfeq : (Finset.Icc 1 M).filter (fun g => g ∣ j) = j.divisors := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hgj⟩ => ⟨hgj, by omega⟩,
        fun ⟨hgj, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hgj hj1, (Nat.le_of_dvd hj1 hgj).trans hjM⟩, hgj⟩⟩
    rw [hfeq]
  have hmult_le : ∀ g ∈ Finset.Icc 1 M,
      (((Finset.Icc 1 M).filter (fun j => g ∣ j)).card : ℝ) ≤ (H : ℝ) / (g : ℝ) := by
    intro g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hg_pos : 0 < (g : ℝ) := by exact_mod_cast hg1
    have hsub : (Finset.Icc 1 M).filter (fun j => g ∣ j) ⊆
        (Finset.Ioc 0 (M)).filter (fun j => g ∣ j) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjI, hgj⟩
      rcases Finset.mem_Icc.mp hjI with ⟨hj1, hjM⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hjM⟩, hgj⟩
    have hcard_nat : ((Finset.Icc 1 M).filter (fun j => g ∣ j)).card ≤ M / g :=
      (Finset.card_le_card hsub).trans (by simp [Nat.Ioc_filter_dvd_card_eq_div])
    calc
      (((Finset.Icc 1 M).filter (fun j => g ∣ j)).card : ℝ)
        ≤ ((M / g : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (M : ℝ) / (g : ℝ) := by
          rw [le_div_iff₀ hg_pos]
          exact_mod_cast Nat.div_mul_le_self M g
      _ ≤ (H : ℝ) / (g : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show M ≤ H by omega)) hg_pos.le
  have hsq_sum_le : (∑ g ∈ Finset.Icc 1 M, 1 / (g : ℝ) ^ (2 : ℕ)) ≤ 2 := by
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc (1 + 1) M) := by
      ext g; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := _root_.RHTower.sum_inv_sq_tail_le (D := 1) le_rfl M
    norm_num at htail ⊢
    exact htail
  calc
    (∑ j ∈ Finset.Icc 1 M, ∑ g ∈ j.divisors, 1 / (g : ℝ))
      = ∑ j ∈ Finset.Icc 1 M, ∑ g ∈ Finset.Icc 1 M, if g ∣ j then 1 / (g : ℝ) else 0 :=
        Finset.sum_congr rfl hdiv_eq
    _ = ∑ g ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, if g ∣ j then 1 / (g : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ g ∈ Finset.Icc 1 M,
          (((Finset.Icc 1 M).filter (fun j => g ∣ j)).card : ℝ) * (1 / (g : ℝ)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ g ∈ Finset.Icc 1 M, ((H : ℝ) / (g : ℝ)) * (1 / (g : ℝ)) :=
        Finset.sum_le_sum fun g hg =>
          mul_le_mul_of_nonneg_right (hmult_le g hg) (by positivity)
    _ = (H : ℝ) * ∑ g ∈ Finset.Icc 1 M, 1 / (g : ℝ) ^ (2 : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ (H : ℝ) * 2 := mul_le_mul_of_nonneg_left hsq_sum_le (Nat.cast_nonneg H)
    _ = 2 * (H : ℝ) := by ring

private lemma inner_productResidueAtom_noWrap (q L : ℕ+) {n₁ n₂ : ℕ}
    (hn₁ : n₁ < (q : ℕ) * (L : ℕ)) (hn₂ : n₂ < (q : ℕ) * (L : ℕ)) :
    (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
        productResidueAtom q L n₁ r t * productResidueAtom q L n₂ r t) =
      if n₁ = n₂ then 1 else 0 := by
  let r₁ : ZMod (q : ℕ) := (n₁ : ZMod (q : ℕ))
  let t₁ : Fin (L : ℕ) := ⟨n₁ / (q : ℕ) % (L : ℕ), Nat.mod_lt _ L.pos⟩
  have hterm : ∀ (r : ZMod (q : ℕ)) (t : Fin (L : ℕ)),
      productResidueAtom q L n₁ r t * productResidueAtom q L n₂ r t =
        if r = r₁ then (if t = t₁ then productResidueAtom q L n₂ r₁ t₁ else 0) else 0 := by
    intro r t
    unfold productResidueAtom
    dsimp only [r₁, t₁]
    by_cases hr : (n₁ : ZMod (q : ℕ)) = r
    · subst hr
      rw [if_pos rfl, if_pos rfl]
      by_cases ht : (⟨n₁ / (q : ℕ) % (L : ℕ), Nat.mod_lt _ L.pos⟩ : Fin (L : ℕ)) = t
      · subst ht; simp
      · rw [if_neg ht, if_neg (Ne.symm ht), zero_mul]
    · rw [if_neg hr, if_neg (Ne.symm hr), zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ r₁, if_pos (Finset.mem_univ r₁),
    Finset.sum_ite_eq' Finset.univ t₁, if_pos (Finset.mem_univ t₁)]
  unfold productResidueAtom
  dsimp only [r₁, t₁]
  by_cases heq : n₁ = n₂
  · subst heq; simp
  · rw [if_neg heq]
    by_cases hr : (n₂ : ZMod (q : ℕ)) = (n₁ : ZMod (q : ℕ))
    · rw [if_pos hr]
      have ht_ne :
          (⟨n₂ / (q : ℕ) % (L : ℕ), Nat.mod_lt _ L.pos⟩ : Fin (L : ℕ)) ≠
            ⟨n₁ / (q : ℕ) % (L : ℕ), Nat.mod_lt _ L.pos⟩ := by
        intro hfin
        have hq_mod : n₂ % (q : ℕ) = n₁ % (q : ℕ) := by
          have := (ZMod.natCast_eq_natCast_iff n₂ n₁ (q : ℕ)).mp hr
          exact this
        have hdiv1 : n₁ / (q : ℕ) < (L : ℕ) :=
          (Nat.div_lt_iff_lt_mul q.pos).mpr (by rw [mul_comm]; exact hn₁)
        have hdiv2 : n₂ / (q : ℕ) < (L : ℕ) :=
          (Nat.div_lt_iff_lt_mul q.pos).mpr (by rw [mul_comm]; exact hn₂)
        have hq_div : n₂ / (q : ℕ) = n₁ / (q : ℕ) := by
          have hv := congrArg Fin.val hfin
          dsimp only at hv
          rwa [Nat.mod_eq_of_lt hdiv2, Nat.mod_eq_of_lt hdiv1] at hv
        apply heq
        rw [← Nat.div_add_mod n₁ (q : ℕ), ← Nat.div_add_mod n₂ (q : ℕ), hq_div, hq_mod]
      rw [if_neg ht_ne]
    · rw [if_neg hr]

private lemma inner_balancedProductRow_noWrap (q h : ℕ+) (k : ℕ) {c₁ c₂ : ℕ}
    (hc12 : c₁ ≤ c₂) (hc2 : c₂ ≤ (q : ℕ) * (h : ℕ)) :
    let L := balancedProductSmoothingWidth q h k
    (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
        balancedProductRow q L k c₁ r t * balancedProductRow q L k c₂ r t) =
      (balancedProductCollisionCount ((q : ℕ) * k) (c₂ - c₁) : ℝ) := by
  intro L
  let X : ℕ := (q : ℕ) * k
  have hrow_fin : ∀ (c : ℕ) (r : ZMod (q : ℕ)) (t : Fin (L : ℕ)),
      balancedProductRow q L k c r t =
        ∑ m : Fin X, ∑ n : Fin X,
          productResidueAtom q L
            (balancedIntervalValue m * balancedIntervalValue n + c) r t := by
    intro c r t
    unfold balancedProductRow balancedIntervalValue
    dsimp only [X]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hrow_fin]
  have hswap :
      (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
          (∑ m₁ : Fin X, ∑ n₁ : Fin X,
              productResidueAtom q L
                (balancedIntervalValue m₁ * balancedIntervalValue n₁ + c₁) r t) *
            (∑ m₂ : Fin X, ∑ n₂ : Fin X,
              productResidueAtom q L
                (balancedIntervalValue m₂ * balancedIntervalValue n₂ + c₂) r t)) =
        ∑ m₁ : Fin X, ∑ m₂ : Fin X, ∑ n₁ : Fin X, ∑ n₂ : Fin X,
          ∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
            productResidueAtom q L
              (balancedIntervalValue m₁ * balancedIntervalValue n₁ + c₁) r t *
              productResidueAtom q L
                (balancedIntervalValue m₂ * balancedIntervalValue n₂ + c₂) r t := by
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (L : ℕ))))]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin X)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod (q : ℕ))))]
    refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ (m₁ m₂ n₁ n₂ : Fin X),
      (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
          productResidueAtom q L
            (balancedIntervalValue m₁ * balancedIntervalValue n₁ + c₁) r t *
            productResidueAtom q L
              (balancedIntervalValue m₂ * balancedIntervalValue n₂ + c₂) r t) =
        if balancedIntervalValue m₁ * balancedIntervalValue n₁ + (c₂ - c₁) =
            balancedIntervalValue m₂ * balancedIntervalValue n₂ then (1 : ℝ) else 0 := by
    intro m₁ m₂ n₁ n₂
    have hw1 := balancedProductSmoothing_noWrap q h k m₁ n₁
      ⟨c₁, Nat.lt_succ_of_le (hc12.trans hc2)⟩
    have hw2 := balancedProductSmoothing_noWrap q h k m₂ n₂
      ⟨c₂, Nat.lt_succ_of_le hc2⟩
    unfold balancedIntervalValue
    dsimp only [L]
    rw [inner_productResidueAtom_noWrap q (balancedProductSmoothingWidth q h k) hw1 hw2]
    have heq_iff :
        (((q : ℕ) * k + m₁.val + 1) * ((q : ℕ) * k + n₁.val + 1) + c₁ =
          ((q : ℕ) * k + m₂.val + 1) * ((q : ℕ) * k + n₂.val + 1) + c₂) ↔
        (((q : ℕ) * k + m₁.val + 1) * ((q : ℕ) * k + n₁.val + 1) + (c₂ - c₁) =
          ((q : ℕ) * k + m₂.val + 1) * ((q : ℕ) * k + n₂.val + 1)) := by omega
    by_cases hcond :
        ((q : ℕ) * k + m₁.val + 1) * ((q : ℕ) * k + n₁.val + 1) + (c₂ - c₁) =
          ((q : ℕ) * k + m₂.val + 1) * ((q : ℕ) * k + n₂.val + 1)
    · rw [if_pos (heq_iff.mpr hcond), if_pos hcond]
    · rw [if_neg (fun h' => hcond (heq_iff.mp h')), if_neg hcond]
  simp_rw [hinner]
  unfold balancedProductCollisionCount balancedProductCollisionFiber
  dsimp only [X]
  push_cast
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => by split_ifs <;> rfl

/-- **Unprojected Smoothing Norm Lower Bound (`‖d_X - A_H d_X‖^2 ≥ C_X(0) / 2 - 16 X^2`):**
for all `q, h : ℕ+` and `k : ℕ` with `4 ≤ q * h` (`X = q * k`, `L = balancedProductSmoothingWidth q h k`),
`∑_{r, t} (balancedProductSmoothingRow q L h k r t)^2 ≥ C_X(0) / 2 - 16 X^2`. -/
theorem sum_balancedProductSmoothingRow_sq_ge (q h : ℕ+) (k : ℕ)
    (hH4 : 4 ≤ (q : ℕ) * (h : ℕ)) :
    let X := (q : ℕ) * k
    let L := balancedProductSmoothingWidth q h k
    (balancedProductCollisionCount X 0 : ℝ) / 2 - 16 * (X : ℝ) ^ 2 ≤
      ∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
        (balancedProductSmoothingRow q L h k r t) ^ 2 := by
  intro X L
  let H : ℕ := (q : ℕ) * (h : ℕ)
  have hH_pos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp only [H]; omega)
  have hpoint : ∀ (r : ZMod (q : ℕ)) (t : Fin (L : ℕ)),
      balancedProductRow q L k H r t ^ 2 -
          2 * balancedProductRow q L k H r t *
            ((∑ j ∈ Finset.range H, balancedProductRow q L k (H - j) r t) / (H : ℝ)) ≤
        (balancedProductSmoothingRow q L h k r t) ^ 2 := by
    intro r t
    unfold balancedProductSmoothingRow
    have hH_cast : (((q : ℕ) : ℝ) * ((h : ℕ) : ℝ)) = (H : ℝ) := by
      dsimp only [H]; push_cast; rfl
    rw [hH_cast]
    dsimp only [H]
    nlinarith [sq_nonneg
      ((∑ j ∈ Finset.range ((q : ℕ) * (h : ℕ)),
          balancedProductRow q L k ((q : ℕ) * (h : ℕ) - j) r t) /
        (((q : ℕ) * (h : ℕ) : ℕ) : ℝ))]
  have hdiag :
      (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ), balancedProductRow q L k H r t ^ 2) =
        (balancedProductCollisionCount X 0 : ℝ) := by
    simp_rw [sq]
    have h0 := inner_balancedProductRow_noWrap q h k (le_rfl : H ≤ H) (le_rfl : H ≤ H)
    dsimp only [L, X, H] at h0 ⊢
    simpa using h0
  have hcross :
      (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
          2 * balancedProductRow q L k H r t *
            ((∑ j ∈ Finset.range H, balancedProductRow q L k (H - j) r t) / (H : ℝ))) =
        (2 / (H : ℝ)) * (balancedProductCollisionCount X 0 : ℝ) +
          (2 / (H : ℝ)) * ∑ j ∈ Finset.Ico 1 H, (balancedProductCollisionCount X j : ℝ) := by
    have hswap :
        (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
            2 * balancedProductRow q L k H r t *
              ((∑ j ∈ Finset.range H, balancedProductRow q L k (H - j) r t) / (H : ℝ))) =
          (2 / (H : ℝ)) *
            ∑ j ∈ Finset.range H,
              ∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
                balancedProductRow q L k (H - j) r t * balancedProductRow q L k H r t := by
      have hterm : ∀ (r : ZMod (q : ℕ)) (t : Fin (L : ℕ)),
          2 * balancedProductRow q L k H r t *
              ((∑ j ∈ Finset.range H, balancedProductRow q L k (H - j) r t) / (H : ℝ)) =
            ∑ j ∈ Finset.range H,
              (2 / (H : ℝ)) *
                (balancedProductRow q L k (H - j) r t * balancedProductRow q L k H r t) := by
        intro r t
        rw [← Finset.mul_sum]
        have h1 : 2 * balancedProductRow q L k H r t *
            ((∑ j ∈ Finset.range H, balancedProductRow q L k (H - j) r t) / (H : ℝ)) =
          (2 / (H : ℝ)) *
            (balancedProductRow q L k H r t *
              ∑ j ∈ Finset.range H, balancedProductRow q L k (H - j) r t) := by ring
        rw [h1, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (L : ℕ))))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hj_eval : ∀ j ∈ Finset.range H,
        (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
            balancedProductRow q L k (H - j) r t * balancedProductRow q L k H r t) =
          (balancedProductCollisionCount X j : ℝ) := by
      intro j hj
      have hj_lt : j < H := Finset.mem_range.mp hj
      have h0 := inner_balancedProductRow_noWrap q h k (Nat.sub_le H j) (le_rfl : H ≤ H)
      have hsub : H - (H - j) = j := by omega
      dsimp only [L, X, H] at h0 ⊢
      rwa [hsub] at h0
    rw [Finset.sum_congr rfl hj_eval]
    have hrange_split : Finset.range H = insert 0 (Finset.Ico 1 H) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange_split, Finset.sum_insert (by simp), mul_add]
  have hoff_le :
      (2 / (H : ℝ)) * (∑ j ∈ Finset.Ico 1 H, (balancedProductCollisionCount X j : ℝ)) ≤
        16 * (X : ℝ) ^ 2 := by
    have hsum_j :
        (∑ j ∈ Finset.Ico 1 H, (balancedProductCollisionCount X j : ℝ)) ≤
          4 * (X : ℝ) ^ 2 * (2 * (H : ℝ)) := by
      calc
        (∑ j ∈ Finset.Ico 1 H, (balancedProductCollisionCount X j : ℝ))
          ≤ ∑ j ∈ Finset.Ico 1 H, (4 * (X : ℝ) ^ 2 * ∑ g ∈ j.divisors, 1 / (g : ℝ)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_pos : 0 < j := (Finset.mem_Ico.mp hj).1
              exact balancedProductCollisionCount_le_reciprocalDivisors X ⟨j, hj_pos⟩
        _ = 4 * (X : ℝ) ^ 2 * ∑ j ∈ Finset.Ico 1 H, ∑ g ∈ j.divisors, 1 / (g : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ 4 * (X : ℝ) ^ 2 * (2 * (H : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (sum_Ico_reciprocalDivisors_le_two_mul (by dsimp only [H]; omega)) (by positivity)
    calc
      (2 / (H : ℝ)) * (∑ j ∈ Finset.Ico 1 H, (balancedProductCollisionCount X j : ℝ))
        ≤ (2 / (H : ℝ)) * (4 * (X : ℝ) ^ 2 * (2 * (H : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ = 16 * (X : ℝ) ^ 2 := by field_simp [hH_pos.ne']; ring
  have h1_sub_2H : (1 / 2 : ℝ) ≤ 1 - 2 / (H : ℝ) := by
    have hHr : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH4
    have h2H : 2 / (H : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hH_pos (by norm_num)]
      linarith
    linarith
  have hsum_point :
      (balancedProductCollisionCount X 0 : ℝ) -
          ((2 / (H : ℝ)) * (balancedProductCollisionCount X 0 : ℝ) +
            (2 / (H : ℝ)) * ∑ j ∈ Finset.Ico 1 H, (balancedProductCollisionCount X j : ℝ)) ≤
        ∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ), (balancedProductSmoothingRow q L h k r t) ^ 2 := by
    have h := Finset.sum_le_sum fun (r : ZMod (q : ℕ)) _ =>
      Finset.sum_le_sum fun (t : Fin (L : ℕ)) _ => hpoint r t
    simp_rw [Finset.sum_sub_distrib] at h
    rwa [hdiag, hcross] at h
  have hC0_half :
      (balancedProductCollisionCount X 0 : ℝ) / 2 ≤
        (1 - 2 / (H : ℝ)) * (balancedProductCollisionCount X 0 : ℝ) := by
    have hnn : 0 ≤ (balancedProductCollisionCount X 0 : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-- **Compensated Product-Smoothing Energy Lower Bound (`‖(1 - P_q)(d_X - A_H d_X)‖^2`):**
removing the entire residue-constant periodic projection `residueFiberMean` still leaves at least
`C_X(0) / 2 - (16 + E_q / (4 q^3)) X^2`. -/
theorem compensatedProductSmoothing_energy_ge (q h : ℕ+) (k : ℕ)
    (hH4 : 4 ≤ (q : ℕ) * (h : ℕ)) :
    let X := (q : ℕ) * k
    let L := balancedProductSmoothingWidth q h k
    (balancedProductCollisionCount X 0 : ℝ) / 2 -
        (16 + productResidueCenteredEnergy q / (4 * ((q : ℕ) : ℝ) ^ 3)) * (X : ℝ) ^ 2 ≤
      ∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
        (balancedProductSmoothingRow q L h k r t -
          residueFiberMean L (balancedProductSmoothingRow q L h k r)) ^ 2 := by
  intro X L
  have henergy := balancedProductSmoothing_energy q L h k
  have hunproj := sum_balancedProductSmoothingRow_sq_ge q h k hH4
  have hEq_nn : 0 ≤ productResidueCenteredEnergy q :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hproj_ub :
      (k : ℝ) ^ 4 / ((L : ℕ) : ℝ) * productResidueCenteredEnergy q ≤
        (productResidueCenteredEnergy q / (4 * ((q : ℕ) : ℝ) ^ 3)) * (X : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [X]; positivity
    have hq_pos : 0 < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
    have hk_pos_r : 0 < (k : ℝ) := by exact_mod_cast hk_pos
    have hL_ge : 4 * ((q : ℕ) : ℝ) * (k : ℝ) ^ 2 ≤ ((L : ℕ) : ℝ) := by
      dsimp only [L, balancedProductSmoothingWidth]
      push_cast
      linarith [Nat.cast_nonneg (h : ℕ)]
    have hL_pos : 0 < ((L : ℕ) : ℝ) := by exact_mod_cast L.pos
    have hfrac : (k : ℝ) ^ 4 / ((L : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 / (4 * ((q : ℕ) : ℝ) ^ 3) := by
      have h1 : (k : ℝ) ^ 4 / ((L : ℕ) : ℝ) ≤
          (k : ℝ) ^ 4 / (4 * ((q : ℕ) : ℝ) * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge
      have h2 : (k : ℝ) ^ 4 / (4 * ((q : ℕ) : ℝ) * (k : ℝ) ^ 2) =
          (X : ℝ) ^ 2 / (4 * ((q : ℕ) : ℝ) ^ 3) := by
        dsimp only [X]
        push_cast
        field_simp [hq_pos.ne', hk_pos_r.ne']
      exact h2 ▸ h1
    calc
      (k : ℝ) ^ 4 / ((L : ℕ) : ℝ) * productResidueCenteredEnergy q
        ≤ ((X : ℝ) ^ 2 / (4 * ((q : ℕ) : ℝ) ^ 3)) * productResidueCenteredEnergy q :=
          mul_le_mul_of_nonneg_right hfrac hEq_nn
      _ = (productResidueCenteredEnergy q / (4 * ((q : ℕ) : ℝ) ^ 3)) * (X : ℝ) ^ 2 := by ring
  dsimp only [X, L] at hunproj hproj_ub ⊢
  linarith [henergy, hunproj, hproj_ub]

/-- **Compensated Balanced Product-Smoothing Divergence (`‖(1 - P_q) f‖^2 / X^2 → +∞`):**
for every fixed modulus `q : ℕ+` and window sequence `h : ℕ → ℕ+` with `4 ≤ q * h(k)` eventually,
the residue-compensated squared smoothing error divided by `(q k)^2` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_compensatedProductSmoothing_div_sq_atTop
    (q : ℕ+) (h : ℕ → ℕ+) (hh : ∀ᶠ k : ℕ in atTop, 4 ≤ (q : ℕ) * (h k : ℕ)) :
    Tendsto
      (fun k : ℕ =>
        let L := balancedProductSmoothingWidth q (h k) k
        (∑ r : ZMod (q : ℕ), ∑ t : Fin (L : ℕ),
          (balancedProductSmoothingRow q L (h k) k r t -
            residueFiberMean L (balancedProductSmoothingRow q L (h k) k r)) ^ 2) /
          (((q : ℕ) * k : ℕ) : ℝ) ^ 2)
      atTop atTop := by
  have hrecip_top :
      Tendsto (fun k : ℕ =>
          ∑ p ∈ (Finset.Icc 11 (((q : ℕ) * k) / 8)).filter Nat.Prime, 1 / (p : ℝ))
        atTop atTop := by
    let u : ℕ → ℝ := fun k => (((q : ℕ) * k) / 8 : ℕ)
    have hu_top : Tendsto u atTop atTop := by
      refine tendsto_atTop.mpr fun M => ?_
      filter_upwards [eventually_ge_atTop (8 * (⌊max 0 M⌋₊ + 1))] with k hk
      have hqk : 8 * (⌊max 0 M⌋₊ + 1) ≤ (q : ℕ) * k :=
        hk.trans (Nat.le_mul_of_pos_left k q.pos)
      have hdiv : ⌊max 0 M⌋₊ + 1 ≤ ((q : ℕ) * k) / 8 :=
        (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [mul_comm]; exact hqk)
      have hlt : M < ((⌊max 0 M⌋₊ + 1 : ℕ) : ℝ) :=
        (le_max_right 0 M).trans_lt (Nat.lt_floor_add_one (max 0 M))
      exact hlt.le.trans (by exact_mod_cast hdiv)
    have hm := _root_.RHTower.tendsto_primeRecipSum_floor_sub_logLog.comp hu_top
    have hloglog_u : Tendsto (fun k : ℕ => Real.log (Real.log (u k))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hu_top)
    have hfull_top : Tendsto (fun k : ℕ => _root_.RHTower.primeRecipSum (((q : ℕ) * k) / 8))
        atTop atTop := by
      refine tendsto_atTop.mpr fun B => ?_
      filter_upwards [hm.eventually (eventually_gt_nhds
          (show _root_.RHTower.mertensConstant - 1 < _root_.RHTower.mertensConstant by linarith)),
        hloglog_u.eventually_ge_atTop (B - (_root_.RHTower.mertensConstant - 1))] with k h1 h2
      dsimp only [Function.comp_def, u] at h1 h2
      rw [Nat.floor_natCast] at h1
      linarith
    let C₁₀ : ℝ := _root_.RHTower.primeRecipSum 10
    refine tendsto_atTop.mpr fun B => ?_
    filter_upwards [hfull_top.eventually_ge_atTop (B + C₁₀),
      eventually_ge_atTop 88] with k hB hk88
    have hdiv10 : 10 ≤ ((q : ℕ) * k) / 8 := by
      have : 88 ≤ (q : ℕ) * k := hk88.trans (Nat.le_mul_of_pos_left k q.pos)
      omega
    have hdiff :
        _root_.RHTower.primeRecipSum (((q : ℕ) * k) / 8) - C₁₀ =
          ∑ p ∈ (Finset.Icc 11 (((q : ℕ) * k) / 8)).filter Nat.Prime, 1 / (p : ℝ) := by
      dsimp only [C₁₀]
      unfold _root_.RHTower.primeRecipSum _root_.RHTower.primeRecipWeight
      have hsub : Finset.Icc 0 10 ⊆ Finset.Icc 0 (((q : ℕ) * k) / 8) :=
        Finset.Icc_subset_Icc_right hdiv10
      have hsdiff : Finset.Icc 0 (((q : ℕ) * k) / 8) \ Finset.Icc 0 10 =
          Finset.Icc 11 (((q : ℕ) * k) / 8) := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by simp [one_div]
    linarith
  let K₀ : ℝ := 16 + productResidueCenteredEnergy q / (4 * ((q : ℕ) : ℝ) ^ 3)
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [hh, eventually_ge_atTop 1,
    hrecip_top.eventually_ge_atTop (64 * (M + K₀))] with k hH4 hk1 hrec
  have hX_pos : 0 < (((q : ℕ) * k : ℕ) : ℝ) ^ 2 :=
    sq_pos_of_pos (by exact_mod_cast Nat.mul_pos q.pos hk1)
  have hcomp := compensatedProductSmoothing_energy_ge q (h k) k hH4
  have hprim := balancedProductCollisionCount_zero_ge_primeHarmonic ((q : ℕ) * k)
  dsimp only at hcomp ⊢
  rw [le_div_iff₀ hX_pos]
  have hcomb :
      (((q : ℕ) * k : ℕ) : ℝ) ^ 2 *
          ((1 / 64 : ℝ) *
            (∑ p ∈ (Finset.Icc 11 (((q : ℕ) * k) / 8)).filter Nat.Prime, 1 / (p : ℝ)) - K₀) ≤
        ∑ r : ZMod (q : ℕ),
          ∑ t : Fin (balancedProductSmoothingWidth q (h k) k : ℕ),
            (balancedProductSmoothingRow q (balancedProductSmoothingWidth q (h k) k) (h k) k r t -
              residueFiberMean (balancedProductSmoothingWidth q (h k) k)
                (balancedProductSmoothingRow q
                  (balancedProductSmoothingWidth q (h k) k) (h k) k r)) ^ 2 := by
    dsimp only [K₀]
    linarith
  have hM_le :
      M * (((q : ℕ) * k : ℕ) : ℝ) ^ 2 ≤
        (((q : ℕ) * k : ℕ) : ℝ) ^ 2 *
          ((1 / 64 : ℝ) *
            (∑ p ∈ (Finset.Icc 11 (((q : ℕ) * k) / 8)).filter Nat.Prime, 1 / (p : ℝ)) - K₀) := by
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (by linarith) hX_pos.le
  exact hM_le.trans hcomb

/-! ## §2. Uniform Subpower Divisor Bound and Vanishing Fixed-Family Projective Coverage -/

private lemma exists_prime_pow_mul_not_dvd :
    ∀ (r : ℕ), 1 ≤ r → ∀ {p : ℕ}, p.Prime → p ∣ r →
      ∃ e m : ℕ, 1 ≤ e ∧ 1 ≤ m ∧ m < r ∧ ¬ p ∣ m ∧ r = p ^ e * m := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      intro hr1 {p} hp hpr
      rcases hpr with ⟨r', hr_eq⟩
      have hr'_pos : 1 ≤ r' := by
        by_contra h0
        have hz : r' = 0 := by omega
        rw [hz, mul_zero] at hr_eq; omega
      have hr'_lt : r' < r := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      by_cases hpr' : p ∣ r'
      · obtain ⟨e', m, he'1, hm1, hm_lt, hnpm, hr'_eq⟩ := ih r' hr'_lt hr'_pos hp hpr'
        refine ⟨e' + 1, m, by omega, hm1, lt_trans hm_lt hr'_lt, hnpm, ?_⟩
        rw [hr_eq, hr'_eq, pow_succ']
        ring
      · refine ⟨1, r', le_rfl, hr'_pos, hr'_lt, hpr', ?_⟩
        rw [pow_one, hr_eq]

private lemma divisors_card_mul_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun p : ℕ × ℕ => fun _ => p.1 * p.2) ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.mem_divisors.mp h1).1 (Nat.mem_divisors.mp h2).1, by positivity⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h11, h12⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h21, h22⟩
    have hd11 : p₁.1 ∣ a := (Nat.mem_divisors.mp h11).1
    have hd12 : p₁.2 ∣ b := (Nat.mem_divisors.mp h12).1
    have hd21 : p₂.1 ∣ a := (Nat.mem_divisors.mp h21).1
    have hd22 : p₂.2 ∣ b := (Nat.mem_divisors.mp h22).1
    have hc_p12_a : Nat.Coprime p₁.2 a := hcop.symm.coprime_dvd_left hd12
    have hc_p22_a : Nat.Coprime p₂.2 a := hcop.symm.coprime_dvd_left hd22
    have h1_dvd_2 : p₁.1 ∣ p₂.1 :=
      (hcop.coprime_dvd_left hd11).coprime_dvd_right hd22 |>.dvd_of_dvd_mul_right
        ⟨p₁.2, heq.symm⟩
    have h2_dvd_1 : p₂.1 ∣ p₁.1 :=
      (hcop.coprime_dvd_left hd21).coprime_dvd_right hd12 |>.dvd_of_dvd_mul_right
        ⟨p₂.2, heq⟩
    have he1 : p₁.1 = p₂.1 := Nat.dvd_antisymm h1_dvd_2 h2_dvd_1
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hd11 ha
    rw [he1] at heq hp1_pos
    exact Prod.ext he1 (Nat.mul_left_cancel hp1_pos heq)
  · intro d hd
    have hd_ab : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    let d₁ := Nat.gcd d a
    let d₂ := Nat.gcd d b
    have hd₁_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hd₂_b : d₂ ∣ b := Nat.gcd_dvd_right d b
    have hcop_12 : Nat.Coprime d₁ d₂ :=
      (hcop.coprime_dvd_left hd₁_a).coprime_dvd_right hd₂_b
    have h12_dvd_d : d₁ * d₂ ∣ d :=
      hcop_12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have hd_dvd_12 : d ∣ d₁ * d₂ := by
      have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d ha
      have hmul_q : d₁ * (d / d₁) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
      have hmul_a : d₁ * (a / d₁) = a := Nat.mul_div_cancel' hd₁_a
      have hcop_qa : Nat.Coprime (d / d₁) (a / d₁) :=
        Nat.coprime_div_gcd_div_gcd hd₁_pos
      have hq_dvd_ab : (d / d₁) ∣ (a / d₁) * b := by
        have h3 : d₁ * (d / d₁) ∣ d₁ * ((a / d₁) * b) := by
          rw [hmul_q, ← mul_assoc, hmul_a]; exact hd_ab
        exact (mul_dvd_mul_iff_left hd₁_pos.ne').mp h3
      have hq_dvd_b : (d / d₁) ∣ b := hcop_qa.dvd_of_dvd_mul_left hq_dvd_ab
      have hq_dvd_d : (d / d₁) ∣ d := ⟨d₁, by rw [mul_comm, hmul_q]⟩
      have hq_dvd_d₂ : (d / d₁) ∣ d₂ := Nat.dvd_gcd hq_dvd_d hq_dvd_b
      rw [← hmul_q]
      exact mul_dvd_mul_left d₁ hq_dvd_d₂
    have hprod_eq : d₁ * d₂ = d := Nat.dvd_antisymm h12_dvd_d hd_dvd_12
    exact ⟨(d₁, d₂), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd₁_a, by omega⟩,
       Nat.mem_divisors.mpr ⟨hd₂_b, by omega⟩⟩, hprod_eq⟩

private lemma two_pow_ge_succ (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega

/-- **Uniform Subpower Divisor Bound (`τ(r) ≤ C_η r^η`):**
for every `η > 0`, there exists an explicit constant `C_η > 0` such that for all `r ≥ 1`,
`(r.divisors.card : ℝ) ≤ C_η * (r : ℝ) ^ η`. -/
theorem exists_divisors_card_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ}, 1 ≤ r →
      (r.divisors.card : ℝ) ≤ C * (r : ℝ) ^ η := by
  let M : ℕ := ⌊(2 : ℝ) ^ (1 / η)⌋₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := 1 + 1 / (η * Real.log 2)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith [show 0 < 1 / (η * Real.log 2) by positivity]
  let w : ℕ → ℝ := fun p => if p ≤ M then K else 1
  have hw_ge1 : ∀ p : ℕ, 1 ≤ w p := by
    intro p; dsimp only [w]; split_ifs
    · exact hK_ge1
    · exact le_rfl
  have hpp_le : ∀ {p : ℕ}, p.Prime → ∀ e : ℕ, 1 ≤ e →
      ((e + 1 : ℕ) : ℝ) ≤ w p * ((p ^ e : ℕ) : ℝ) ^ η := by
    intro p hp e _he1
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hpe_rpow : ((p ^ e : ℕ) : ℝ) ^ η = ((p : ℝ) ^ η) ^ e := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e,
        ← Real.rpow_mul hp_pos.le, mul_comm (e : ℝ) η,
        Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    dsimp only [w]
    split_ifs with hpM
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlog_ge : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log zero_lt_two hp2
      have hexp_ge : 1 + (η * Real.log 2) * (e : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ η := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le,
          Real.rpow_def_of_pos hp_pos]
        have h1 : 1 + Real.log (p : ℝ) * ((e : ℝ) * η) ≤
            Real.exp (Real.log (p : ℝ) * ((e : ℝ) * η)) := by
          linarith [Real.add_one_le_exp (Real.log (p : ℝ) * ((e : ℝ) * η))]
        have h2 : (η * Real.log 2) * (e : ℝ) ≤ Real.log (p : ℝ) * ((e : ℝ) * η) := by
          have : η * Real.log 2 ≤ η * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge hη.le
          nlinarith [Nat.cast_nonneg e]
        linarith
      let c : ℝ := η * Real.log 2
      have hc_pos : 0 < c := mul_pos hη hlog2_pos
      have halg : ((e + 1 : ℕ) : ℝ) ≤ K * (1 + c * (e : ℝ)) := by
        dsimp only [K, c]
        push_cast
        have hcancel : (1 / (η * Real.log 2)) * ((η * Real.log 2) * (e : ℝ)) = (e : ℝ) := by
          field_simp [hc_pos.ne']
        have hpos_term : 0 ≤ 1 / (η * Real.log 2) + (η * Real.log 2) * (e : ℝ) := by positivity
        linarith
      exact halg.trans (mul_le_mul_of_nonneg_left hexp_ge ( zero_le_one.trans hK_ge1))
    · rw [one_mul, hpe_rpow]
      push_neg at hpM
      have hgt : (2 : ℝ) ^ (1 / η) < (p : ℝ) := Nat.lt_of_floor_lt hpM
      have h2_le_pη : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        have h := Real.rpow_le_rpow (by positivity) hgt.le hη.le
        rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ 1 hη.ne', Real.rpow_one] at h
        exact h
      calc
        ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast two_pow_ge_succ e
        _ = (2 : ℝ) ^ e := Nat.cast_pow 2 e
        _ ≤ ((p : ℝ) ^ η) ^ e := pow_le_pow_left₀ zero_le_two h2_le_pη e
  have hmain : ∀ r : ℕ, 1 ≤ r →
      (r.divisors.card : ℝ) ≤ (∏ p ∈ r.primeFactors, w p) * (r : ℝ) ^ η := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro hr1
        rcases eq_or_lt_of_le hr1 with rfl | hr2
        · simp
        let p := r.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpr : p ∣ r := Nat.minFac_dvd r
        obtain ⟨e, m, he1, hm1, hm_lt, hnpm, hr_eq⟩ :=
          exists_prime_pow_mul_not_dvd r hr1 hp hpr
        have hcop_pem : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hnpm).pow_left e
        have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
        have hcard_mul : r.divisors.card = (e + 1) * m.divisors.card := by
          rw [hr_eq, divisors_card_mul_of_coprime hpe1 hm1 hcop_pem,
            Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        have hp_mem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩
        have hm_sub : m.primeFactors ⊆ r.primeFactors.erase p := by
          intro q hq
          rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hqm, _⟩
          have hqr : q ∣ r := hr_eq ▸ dvd_mul_of_dvd_right hqm (p ^ e)
          have hqp : q ≠ p := fun hEq => hnpm (hEq ▸ hqm)
          exact Finset.mem_erase.mpr ⟨hqp, Nat.mem_primeFactors.mpr ⟨hq_pr, hqr, by omega⟩⟩
        have hprod_m_le :
            (∏ q ∈ m.primeFactors, w q) ≤ ∏ q ∈ r.primeFactors.erase p, w q :=
          Finset.prod_le_prod_of_subset_of_one_le' hm_sub (fun q _ _ => hw_ge1 q)
        have hprod_split :
            w p * (∏ q ∈ r.primeFactors.erase p, w q) = ∏ q ∈ r.primeFactors, w q :=
          Finset.mul_prod_erase r.primeFactors w hp_mem
        have hr_rpow : (r : ℝ) ^ η = ((p ^ e : ℕ) : ℝ) ^ η * (m : ℝ) ^ η := by
          rw [hr_eq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        have ih_m := ih m hm_lt hm1
        have hpe_bnd := hpp_le hp e he1
        calc
          (r.divisors.card : ℝ)
            = ((e + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ) := by rw [hcard_mul, Nat.cast_mul]
          _ ≤ (w p * ((p ^ e : ℕ) : ℝ) ^ η) *
                ((∏ q ∈ m.primeFactors, w q) * (m : ℝ) ^ η) :=
              mul_le_mul hpe_bnd ih_m (Nat.cast_nonneg _) (by positivity)
          _ ≤ (w p * ((p ^ e : ℕ) : ℝ) ^ η) *
                ((∏ q ∈ r.primeFactors.erase p, w q) * (m : ℝ) ^ η) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hprod_m_le (by positivity)) (by positivity)
          _ = (w p * (∏ q ∈ r.primeFactors.erase p, w q)) *
                (((p ^ e : ℕ) : ℝ) ^ η * (m : ℝ) ^ η) := by ring
          _ = (∏ q ∈ r.primeFactors, w q) * (r : ℝ) ^ η := by rw [hprod_split, hr_rpow]
  refine ⟨K ^ M, pow_pos (lt_of_lt_of_le zero_lt_one hK_ge1) M, fun {r} hr1 => ?_⟩
  have hprod_le_KM : (∏ p ∈ r.primeFactors, w p) ≤ K ^ M := by
    have hfilt :
        (∏ p ∈ r.primeFactors, w p) =
          ∏ p ∈ r.primeFactors.filter (fun p => p ≤ M), K := by
      dsimp only [w]
      rw [← Finset.prod_filter_mul_prod_filter_not r.primeFactors (fun p => p ≤ M)]
      have h1 : (∏ x ∈ r.primeFactors.filter (fun p => p ≤ M), if x ≤ M then K else 1) =
          ∏ _x ∈ r.primeFactors.filter (fun p => p ≤ M), K :=
        Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_filter.mp hx).2
      have h2 : (∏ x ∈ r.primeFactors.filter (fun p => ¬ p ≤ M), if x ≤ M then K else 1) = 1 :=
        Finset.prod_eq_one fun x hx => if_neg (Finset.mem_filter.mp hx).2
      rw [h1, h2, mul_one]
    rw [hfilt, Finset.prod_const]
    have hsub : r.primeFactors.filter (fun p => p ≤ M) ⊆ Finset.Icc 1 M := by
      intro p hp_f
      rcases Finset.mem_filter.mp hp_f with ⟨hp_pf, hpM⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_pf).one_le, hpM⟩
    have hcard_le : (r.primeFactors.filter (fun p => p ≤ M)).card ≤ M :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact pow_le_pow_right₀ hK_ge1 hcard_le
  exact (hmain r hr1).trans (mul_le_mul_of_nonneg_right hprod_le_KM (by positivity))

/-- **Vanishing Fixed-Family Projective Coverage on Polynomial-Size Integer Rectangles:**
for any `δ > 0`, `K ≥ 0`, `A ≥ 0`, any polylogarithmic family `#(I T) ≤ (1 + log T)^K` of
nonsingular non-diagonal projective transformations of polynomial determinant height
`|(g T i).det| ≤ T^A` covers `o(#(S T) · #(U T))` lattice pairs on rectangles `#(S T), #(U T) ≥ T^δ`
as `T → ∞`. -/
theorem tendsto_projectiveFamily_coverage_ratio_zero
    {δ K A : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (I : ℕ → Finset ℕ) (g : ℕ → ℕ → ProjectiveCoefficients)
    (S U : ℕ → Finset ℤ)
    (hI : ∀ᶠ T : ℕ in atTop, ((I T).card : ℝ) ≤ (1 + Real.log (T : ℝ)) ^ K)
    (hS : ∀ᶠ T : ℕ in atTop, (T : ℝ) ^ δ ≤ ((S T).card : ℝ))
    (hU : ∀ᶠ T : ℕ in atTop, (T : ℝ) ^ δ ≤ ((U T).card : ℝ))
    (hg : ∀ᶠ T : ℕ in atTop, ∀ i ∈ I T,
      (g T i).det ≠ 0 ∧ ((g T i).c ≠ 0 ∨ (g T i).b ≠ 0) ∧
        (((g T i).det.natAbs : ℕ) : ℝ) ≤ (T : ℝ) ^ A) :
    Tendsto
      (fun T : ℕ =>
        (((I T).biUnion
            (fun i => (g T i).jointIntegralReturns (T : ℤ) (S T) (U T))).card : ℝ) /
          (((S T).card : ℝ) * ((U T).card : ℝ)))
      atTop (𝓝 0) := by
  let η : ℝ := δ / (4 * (A + 2))
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cη, hCη, htau⟩ := exists_divisors_card_le_rpow hη
  let m : ℕ := ⌊K⌋₊ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
  let α : ℝ := δ / (4 * (m : ℝ))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let C_log : ℝ := (1 + 1 / α) ^ m
  have hC_log_pos : 0 < C_log := by dsimp only [C_log]; positivity
  have hret_le_card : ∀ (h : ProjectiveCoefficients) (W : Finset ℤ),
      h.returnCap W ≤ W.card := by
    intro h W
    unfold ProjectiveCoefficients.returnCap
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hbound_zero :
      Tendsto (fun T : ℕ => (4 * Cη * C_log) / (T : ℝ) ^ (δ / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (show 0 < δ / 2 by positivity)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hbound_zero
  filter_upwards [eventually_ge_atTop 1, hI, hS, hU, hg]
    with T hT1 hIT hST hUT hgT
  have hT_pos : 0 < (T : ℝ) := by exact_mod_cast hT1
  have hT_ge1 : 1 ≤ (T : ℝ) := by exact_mod_cast hT1
  have hTd_pos : 0 < (T : ℝ) ^ δ := Real.rpow_pos_of_pos hT_pos δ
  have hS_pos : 0 < ((S T).card : ℝ) := lt_of_lt_of_le hTd_pos hST
  have hU_pos : 0 < ((U T).card : ℝ) := lt_of_lt_of_le hTd_pos hUT
  have hlog_pow : (1 + Real.log (T : ℝ)) ^ K ≤ C_log * (T : ℝ) ^ (δ / 4) := by
    have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
    have h1log_ge1 : 1 ≤ 1 + Real.log (T : ℝ) := by linarith
    have hK_le_m : K ≤ (m : ℝ) := (Nat.lt_floor_add_one K).le
    have h1 : (1 + Real.log (T : ℝ)) ^ K ≤ (1 + Real.log (T : ℝ)) ^ m := by
      rw [← Real.rpow_natCast (1 + Real.log (T : ℝ)) m]
      exact Real.rpow_le_rpow_of_exponent_le h1log_ge1 hK_le_m
    have h2 : 1 + Real.log (T : ℝ) ≤ (1 + 1 / α) * (1 + α * Real.log (T : ℝ)) := by
      have hcancel : (1 / α) * (α * Real.log (T : ℝ)) = Real.log (T : ℝ) := by
        field_simp [hα_pos.ne']
      have hextra : 0 ≤ 1 / α + α * Real.log (T : ℝ) := by positivity
      linarith
    have h3 : 1 + α * Real.log (T : ℝ) ≤ (T : ℝ) ^ α := by
      rw [Real.rpow_def_of_pos hT_pos α, mul_comm (Real.log (T : ℝ)) α]
      linarith [Real.add_one_le_exp (α * Real.log (T : ℝ))]
    have hbase : 1 + Real.log (T : ℝ) ≤ (1 + 1 / α) * (T : ℝ) ^ α :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc
      (1 + Real.log (T : ℝ)) ^ K ≤ (1 + Real.log (T : ℝ)) ^ m := h1
      _ ≤ ((1 + 1 / α) * (T : ℝ) ^ α) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
      _ = C_log * ((T : ℝ) ^ α) ^ m := mul_pow _ _ _
      _ = C_log * (T : ℝ) ^ (δ / 4) := by
          congr 1
          rw [← Real.rpow_natCast ((T : ℝ) ^ α) m, ← Real.rpow_mul hT_pos.le]
          congr 1
          dsimp only [α]
          field_simp [hm_pos.ne']
  have hmember : ∀ i ∈ I T,
      (((g T i).returnCap (S T) *
          ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) : ℕ) : ℝ) ≤
        (2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ)) := by
    intro i hi
    rcases hgT i hi with ⟨hdet_ne, hcb, hdet_ub⟩
    by_cases hc : (g T i).c ≠ 0
    · have hrc1 : (g T i).returnCap (S T) ≤ 2 * (g T i).det.natAbs.divisors.card := by
        unfold ProjectiveCoefficients.returnCap
        rw [if_neg (fun h => h.elim hc hdet_ne)]
        exact min_le_right _ _
      have hrc2 : ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) ≤ (U T).card :=
        hret_le_card _ _
      have hdet_pos : 1 ≤ (g T i).det.natAbs := Int.natAbs_pos.mpr hdet_ne
      have hAη_le : A * η ≤ δ / 4 := by
        dsimp only [η]
        have hden : 0 < 4 * (A + 2) := by positivity
        rw [show A * (δ / (4 * (A + 2))) = (A * δ) / (4 * (A + 2)) by ring,
          div_le_div_iff₀ hden (by norm_num)]
        nlinarith
      have hdiv_le :
          (((g T i).det.natAbs.divisors.card : ℕ) : ℝ) ≤ Cη * (T : ℝ) ^ (δ / 4) := by
        calc
          (((g T i).det.natAbs.divisors.card : ℕ) : ℝ)
            ≤ Cη * (((g T i).det.natAbs : ℕ) : ℝ) ^ η := htau hdet_pos
          _ ≤ Cη * ((T : ℝ) ^ A) ^ η :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hdet_ub hη.le) hCη.le
          _ = Cη * (T : ℝ) ^ (A * η) := by rw [← Real.rpow_mul hT_pos.le]
          _ ≤ Cη * (T : ℝ) ^ (δ / 4) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hT_ge1 hAη_le) hCη.le
      have hnat_mul :
          (((g T i).returnCap (S T) *
              ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) : ℕ) : ℝ) ≤
            (2 * (((g T i).det.natAbs.divisors.card : ℕ) : ℝ)) * ((U T).card : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hrc1 hrc2
      calc
        (((g T i).returnCap (S T) *
            ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) : ℕ) : ℝ)
          ≤ (2 * (((g T i).det.natAbs.divisors.card : ℕ) : ℝ)) * ((U T).card : ℝ) := hnat_mul
        _ ≤ (2 * (Cη * (T : ℝ) ^ (δ / 4))) * ((U T).card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv_le zero_le_two) (Nat.cast_nonneg _)
        _ ≤ (2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ)) := by
            have hSU : ((U T).card : ℝ) ≤ ((S T).card : ℝ) + ((U T).card : ℝ) := by
              linarith [Nat.cast_nonneg (S T).card]
            calc
              (2 * (Cη * (T : ℝ) ^ (δ / 4))) * ((U T).card : ℝ)
                = (2 * Cη * (T : ℝ) ^ (δ / 4)) * ((U T).card : ℝ) := by ring
              _ ≤ (2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hSU (by positivity)
    · push_neg at hc
      have hb : (g T i).b ≠ 0 := hcb.resolve_left (not_not.mpr hc)
      have hcol_c : ((g T i).columnCoordinates (T : ℤ)).c = (g T i).b := rfl
      have hT_z_ne : (T : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show T ≠ 0 by omega))
      have hcol_det : ((g T i).columnCoordinates (T : ℤ)).det = (T : ℤ) ^ 2 * (g T i).det :=
        ProjectiveCoefficients.det_columnCoordinates (g T i) (T : ℤ)
      have hcol_det_ne : ((g T i).columnCoordinates (T : ℤ)).det ≠ 0 := by
        rw [hcol_det]
        exact mul_ne_zero hT_z_ne hdet_ne
      have hrc1 : (g T i).returnCap (S T) ≤ (S T).card := hret_le_card _ _
      have hrc2 :
          ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) ≤
            2 * ((g T i).columnCoordinates (T : ℤ)).det.natAbs.divisors.card := by
        unfold ProjectiveCoefficients.returnCap
        rw [if_neg (fun h => h.elim (fun h0 => hb (hcol_c ▸ h0)) hcol_det_ne)]
        exact min_le_right _ _
      have hcdet_pos : 1 ≤ ((g T i).columnCoordinates (T : ℤ)).det.natAbs :=
        Int.natAbs_pos.mpr hcol_det_ne
      have hcdet_ub :
          ((((g T i).columnCoordinates (T : ℤ)).det.natAbs : ℕ) : ℝ) ≤ (T : ℝ) ^ (A + 2) := by
        rw [hcol_det, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_mul,
          Nat.cast_pow]
        calc
          (T : ℝ) ^ 2 * (((g T i).det.natAbs : ℕ) : ℝ)
            ≤ (T : ℝ) ^ 2 * (T : ℝ) ^ A :=
              mul_le_mul_of_nonneg_left hdet_ub (sq_nonneg _)
          _ = (T : ℝ) ^ (A + 2) := by
              rw [← Real.rpow_natCast (T : ℝ) 2, ← Real.rpow_add hT_pos, add_comm]
              norm_num
      have hdiv_le :
          ((((g T i).columnCoordinates (T : ℤ)).det.natAbs.divisors.card : ℕ) : ℝ) ≤
            Cη * (T : ℝ) ^ (δ / 4) := by
        calc
          ((((g T i).columnCoordinates (T : ℤ)).det.natAbs.divisors.card : ℕ) : ℝ)
            ≤ Cη * ((((g T i).columnCoordinates (T : ℤ)).det.natAbs : ℕ) : ℝ) ^ η :=
              htau hcdet_pos
          _ ≤ Cη * ((T : ℝ) ^ (A + 2)) ^ η :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hcdet_ub hη.le) hCη.le
          _ = Cη * (T : ℝ) ^ (δ / 4) := by
              rw [← Real.rpow_mul hT_pos.le]
              congr 2
              dsimp only [η]
              have hA2 : A + 2 ≠ 0 := by linarith
              field_simp [hA2]
      have hnat_mul :
          (((g T i).returnCap (S T) *
              ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) : ℕ) : ℝ) ≤
            ((S T).card : ℝ) *
              (2 * ((((g T i).columnCoordinates (T : ℤ)).det.natAbs.divisors.card : ℕ) : ℝ)) := by
        exact_mod_cast Nat.mul_le_mul hrc1 hrc2
      calc
        (((g T i).returnCap (S T) *
            ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) : ℕ) : ℝ)
          ≤ ((S T).card : ℝ) *
              (2 * ((((g T i).columnCoordinates (T : ℤ)).det.natAbs.divisors.card : ℕ) : ℝ)) :=
            hnat_mul
        _ ≤ ((S T).card : ℝ) * (2 * (Cη * (T : ℝ) ^ (δ / 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiv_le zero_le_two) (Nat.cast_nonneg _)
        _ ≤ (2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ)) := by
            have hSU : ((S T).card : ℝ) ≤ ((S T).card : ℝ) + ((U T).card : ℝ) := by
              linarith [Nat.cast_nonneg (U T).card]
            calc
              ((S T).card : ℝ) * (2 * (Cη * (T : ℝ) ^ (δ / 4)))
                = (2 * Cη * (T : ℝ) ^ (δ / 4)) * ((S T).card : ℝ) := by ring
              _ ≤ (2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hSU (by positivity)
  have hfam_nat := ProjectiveCoefficients.card_jointIntegralReturns_family_le
    (I T) (g T) (T : ℤ) (S T) (U T)
  have hfam_real :
      ((((I T).biUnion
          (fun i => (g T i).jointIntegralReturns (T : ℤ) (S T) (U T))).card : ℕ) : ℝ) ≤
        ((I T).card : ℝ) *
          ((2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ))) := by
    calc
      ((((I T).biUnion
          (fun i => (g T i).jointIntegralReturns (T : ℤ) (S T) (U T))).card : ℕ) : ℝ)
        ≤ ∑ i ∈ I T,
            (((g T i).returnCap (S T) *
              ((g T i).columnCoordinates (T : ℤ)).returnCap (U T) : ℕ) : ℝ) := by
          exact_mod_cast hfam_nat
      _ ≤ ∑ _i ∈ I T,
            (2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ)) :=
          Finset.sum_le_sum hmember
      _ = ((I T).card : ℝ) *
            ((2 * Cη * (T : ℝ) ^ (δ / 4)) * (((S T).card : ℝ) + ((U T).card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hSU_ratio :
      (((S T).card : ℝ) + ((U T).card : ℝ)) / (((S T).card : ℝ) * ((U T).card : ℝ)) ≤
        2 / (T : ℝ) ^ δ := by
    have hsplit :
        (((S T).card : ℝ) + ((U T).card : ℝ)) / (((S T).card : ℝ) * ((U T).card : ℝ)) =
          1 / ((U T).card : ℝ) + 1 / ((S T).card : ℝ) := by
      field_simp [hS_pos.ne', hU_pos.ne']
      ring
    rw [hsplit]
    have h1 : 1 / ((U T).card : ℝ) ≤ 1 / (T : ℝ) ^ δ :=
      one_div_le_one_div_of_le hTd_pos hUT
    have h2 : 1 / ((S T).card : ℝ) ≤ 1 / (T : ℝ) ^ δ :=
      one_div_le_one_div_of_le hTd_pos hST
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hI_le : ((I T).card : ℝ) ≤ C_log * (T : ℝ) ^ (δ / 4) := hIT.trans hlog_pow
  calc
    ((((I T).biUnion
        (fun i => (g T i).jointIntegralReturns (T : ℤ) (S T) (U T))).card : ℕ) : ℝ) /
        (((S T).card : ℝ) * ((U T).card : ℝ))
      ≤ (((I T).card : ℝ) * (2 * Cη * (T : ℝ) ^ (δ / 4))) *
          ((((S T).card : ℝ) + ((U T).card : ℝ)) / (((S T).card : ℝ) * ((U T).card : ℝ))) := by
        rw [mul_div_assoc']
        have hden_pos : 0 < ((S T).card : ℝ) * ((U T).card : ℝ) := mul_pos hS_pos hU_pos
        have h1 := div_le_div_of_nonneg_right hfam_real hden_pos.le
        simpa [mul_assoc, mul_div_assoc] using h1
    _ ≤ ((C_log * (T : ℝ) ^ (δ / 4)) * (2 * Cη * (T : ℝ) ^ (δ / 4))) * (2 / (T : ℝ) ^ δ) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hI_le (by positivity))
          hSU_ratio (by positivity) (by positivity)
    _ = (4 * Cη * C_log) * (((T : ℝ) ^ (δ / 4) * (T : ℝ) ^ (δ / 4)) / (T : ℝ) ^ δ) := by ring
    _ = (4 * Cη * C_log) / (T : ℝ) ^ (δ / 2) := by
        have hpow_half : (T : ℝ) ^ (δ / 4) * (T : ℝ) ^ (δ / 4) = (T : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_add hT_pos]; congr 1; ring
        have hpow_full : (T : ℝ) ^ δ = (T : ℝ) ^ (δ / 2) * (T : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_add hT_pos]; congr 1; ring
        have hhalf_ne : (T : ℝ) ^ (δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
        rw [hpow_half, hpow_full, mul_div_assoc',
          mul_div_mul_right (4 * Cη * C_log) ((T : ℝ) ^ (δ / 2)) hhalf_ne]

end
end GaloisForLFunctions.Goldbach.Dilation

#print axioms GaloisForLFunctions.Goldbach.Dilation.balancedProductCollisionCount_zero_ge_primeHarmonic
#print axioms GaloisForLFunctions.Goldbach.Dilation.sum_Ico_reciprocalDivisors_le_two_mul
#print axioms GaloisForLFunctions.Goldbach.Dilation.sum_balancedProductSmoothingRow_sq_ge
#print axioms GaloisForLFunctions.Goldbach.Dilation.compensatedProductSmoothing_energy_ge
#print axioms GaloisForLFunctions.Goldbach.Dilation.tendsto_compensatedProductSmoothing_div_sq_atTop
#print axioms GaloisForLFunctions.Goldbach.Dilation.exists_divisors_card_le_rpow
#print axioms GaloisForLFunctions.Goldbach.Dilation.tendsto_projectiveFamily_coverage_ratio_zero
