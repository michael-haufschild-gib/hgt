import GaloisForLFunctions.goldbach.CircleMethod.BandMatchedMinimalHalfGridAndEdgeSpike

/-!
# Exact Modulo-`2q` Rational Subgrid Parseval Identity, `q / φ(2q)` Reduced-Residue Amplification, and `50%` Even/Odd Energy Equipartition

On a structured half-grid `R' = q * M` (`R = 2 * q * M`), the `q` periodic rational major-arc
centers `{a * M : a < q}` capture all reduced and non-reduced rational frequencies of denominator
dividing `2 q`. This module proves:

1. **Exact modulo-`2q` rational subgrid Parseval identity
   (`sum_norm_sq_dyadicPrimeGridSum_subgrid_eq`):**
   For every `N ≥ 2`, `q ≥ 1`, and `M ≥ 1`,
   `(1 / q) ∑_{a < q} ‖dyadicPrimeGridSum (2 * q * M) N (a * M)‖² = ∑_{u < 2 q} (dyadicPrimeResidueLogSum N (2 * q) u)²`.

2. **Unconditional `q / φ(2q)` reduced-residue major-arc energy amplification
   (`sum_norm_sq_subgrid_ge_totient_amplified`):**
   Whenever `2 * q ≤ N`, every prime `p ∈ (N, 2 N]` is coprime to `2 * q`, concentrating the
   residue distribution onto the `φ(2 q)` reduced classes and forcing
   `(q / (2 * q).totient) * (∑_{N < p ≤ 2 N} log p)² ≤ ∑_{a < q} ‖dyadicPrimeGridSum (2 * q * M) N (a * M)‖²`.

3. **Exact `50% / 50%` even/odd subgrid energy equipartition & `50%`-density `L²` obstruction
   (`even_odd_subgrid_energy_equipartition`, `even_subgrid_minorArc_l2_obstruction`):**
   Even when `N ≤ 2 * q` at `M = 2` (`R' = 2 * q`, where the rational subgrid `{2 a : a < q}` covers
   half of the entire discrete circle), distinct primes in `(N, 2 N]` occupy distinct residue
   classes modulo `2 * q`, forcing `∑_{a < q} ‖S_{4 q, N}(2 a)‖² = q ∑ (log p)² = ∑_{a < q} ‖S_{4 q, N}(2 a + 1)‖²`
   and obstructing single-target minor-arc `L²` domination at every target `K`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact Modulo-`2q` Rational Subgrid Parseval Identity -/

/-- Dyadic prime log-sum restricted to a residue class `p % m = u`. -/
def dyadicPrimeResidueLogSum (N m u : ℕ) : ℝ :=
  ∑ p ∈ ((Ioc N (2 * N)).filter Nat.Prime).filter (fun p => p % m = u), Real.log p

private lemma sum_ex_mul_div_mod_aux {q : ℕ} (hq : 0 < q) (d : ℤ) :
    ∑ a ∈ range q, ex ((d : ℝ) * (a : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
  have hqz_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqr_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let r : ℤ := d % (q : ℤ)
  let k : ℤ := d / (q : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg d hqz_pos.ne'
  have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos d hqz_pos
  have hd_eq : d = r + (q : ℤ) * k := (Int.emod_add_mul_ediv d (q : ℤ)).symm
  have hterm : ∀ a : ℕ,
      ex ((d : ℝ) * (a : ℝ) / (q : ℝ)) = ex ((r : ℝ) * (a : ℝ) / (q : ℝ)) := fun a => by
    have harg : (d : ℝ) * (a : ℝ) / (q : ℝ) =
        (r : ℝ) * (a : ℝ) / (q : ℝ) + (((k * (a : ℤ) : ℤ) : ℝ)) := by
      have hdc : (d : ℝ) = (r : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hd_eq
      rw [hdc]; push_cast; field_simp [hqr_ne]
    rw [harg, ex_add_int]
  simp_rw [hterm]
  have hsum := sum_ex_mul_div (R := q) hq (d := r)
    (abs_lt.mpr ⟨by linarith only [hr_nonneg, hqz_pos], hr_lt⟩)
  rw [hsum]
  have hdvd_iff : (r = 0) ↔ ((q : ℤ) ∣ d) := Int.dvd_iff_emod_eq_zero.symm
  by_cases hdvd : (q : ℤ) ∣ d
  · rw [if_pos (hdvd_iff.mpr hdvd), if_pos hdvd]
  · rw [if_neg (fun h => hdvd (hdvd_iff.mp h)), if_neg hdvd]

private lemma dvd_half_diff_iff_mod_two_mul_eq {q m₁ m₂ : ℕ} (hq : 0 < q) :
    ((q : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ))) ↔ (2 * m₁ + 1) % (2 * q) = (2 * m₂ + 1) % (2 * q) := by
  let p₁ := 2 * m₁ + 1
  let p₂ := 2 * m₂ + 1
  let a₁ := p₁ / (2 * q)
  let a₂ := p₂ / (2 * q)
  let r₁ := p₁ % (2 * q)
  let r₂ := p₂ % (2 * q)
  have h1 : 2 * q * a₁ + r₁ = p₁ := Nat.div_add_mod p₁ (2 * q)
  have h2 : 2 * q * a₂ + r₂ = p₂ := Nat.div_add_mod p₂ (2 * q)
  have hr1_lt : r₁ < 2 * q := Nat.mod_lt p₁ (by omega)
  have hr2_lt : r₂ < 2 * q := Nat.mod_lt p₂ (by omega)
  have hz1 : (p₁ : ℤ) = 2 * (q : ℤ) * (a₁ : ℤ) + (r₁ : ℤ) := by exact_mod_cast h1.symm
  have hz2 : (p₂ : ℤ) = 2 * (q : ℤ) * (a₂ : ℤ) + (r₂ : ℤ) := by exact_mod_cast h2.symm
  have hp_diff : (p₁ : ℤ) - (p₂ : ℤ) = 2 * ((m₁ : ℤ) - (m₂ : ℤ)) := by
    dsimp only [p₁, p₂]; push_cast; ring
  constructor
  · rintro ⟨k, hk⟩
    have hr_eq : (r₁ : ℤ) - (r₂ : ℤ) = 2 * (q : ℤ) * (k - (a₁ : ℤ) + (a₂ : ℤ)) := by
      linarith
    have hr_lo : -(2 * (q : ℤ)) < (r₁ : ℤ) - (r₂ : ℤ) := by omega
    have hr_hi : (r₁ : ℤ) - (r₂ : ℤ) < 2 * (q : ℤ) := by omega
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    have hk0 : k - (a₁ : ℤ) + (a₂ : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : k - (a₁ : ℤ) + (a₂ : ℤ) ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ k - (a₁ : ℤ) + (a₂ : ℤ) := by omega
        nlinarith
    have hr0 : (r₁ : ℤ) - (r₂ : ℤ) = 0 := by rw [hr_eq, hk0, mul_zero]
    exact Int.ofNat.inj (sub_eq_zero.mp hr0)
  · intro hmod
    change r₁ = r₂ at hmod
    refine ⟨(a₁ : ℤ) - (a₂ : ℤ), ?_⟩
    have hr0 : (r₁ : ℤ) = (r₂ : ℤ) := by exact_mod_cast hmod
    linarith

private lemma odd_of_dyadic_prime_subgrid {N p : ℕ} (hN : 2 ≤ N)
    (hp : p ∈ (Ioc N (2 * N)).filter Nat.Prime) : p % 2 = 1 := by
  obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
  have hp_gt2 : 2 < p := lt_of_le_of_lt hN (mem_Ioc.mp hmem).1
  by_contra hmod
  have hdvd2 : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases (Nat.dvd_prime hpr).mp hdvd2 with h1 | hEq <;> omega

/-- **Exact modulo-`2q` rational subgrid Parseval identity:**
for every `N ≥ 2`, `q ≥ 1`, and `M ≥ 1`, averaging `‖dyadicPrimeGridSum (2 * q * M) N (a * M)‖²`
over the `q` rational major-arc centers `a ∈ range q` equals the sum of squared prime log-weights
across the `2 q` residue classes modulo `2 q`. -/
theorem sum_norm_sq_dyadicPrimeGridSum_subgrid_eq {N q M : ℕ}
    (hN : 2 ≤ N) (hq : 0 < q) (hM : 0 < M) :
    (1 / (q : ℝ)) *
        ∑ a ∈ range q, ‖dyadicPrimeGridSum (2 * q * M) N (a * M)‖ ^ 2 =
      ∑ u ∈ range (2 * q), (dyadicPrimeResidueLogSum N (2 * q) u) ^ 2 := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  let P := (Ioc N (2 * N)).filter Nat.Prime
  apply Complex.ofReal_injective
  push_cast
  have hnorm_term : ∀ a : ℕ,
      (‖dyadicPrimeGridSum (2 * q * M) N (a * M)‖ : ℂ) ^ 2 =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ)) := by
    intro a
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold dyadicPrimeGridSum
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_ex]
    have hex_diff :
        ex ((p₁ : ℝ) * ((a * M : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)) *
            ex (-((p₂ : ℝ) * ((a * M : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ))) =
          ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ)) := by
      rw [← ex_add]
      congr 1
      push_cast
      field_simp [hqr, hMr]
      ring
    calc
      (Real.log p₁ : ℂ) * ex ((p₁ : ℝ) * ((a * M : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)) *
          ((Real.log p₂ : ℂ) * ex (-((p₂ : ℝ) * ((a * M : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ))))
        = ((Real.log p₁ : ℂ) * (Real.log p₂ : ℂ)) *
            (ex ((p₁ : ℝ) * ((a * M : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)) *
              ex (-((p₂ : ℝ) * ((a * M : ℕ) : ℝ) / ((2 * q * M : ℕ) : ℝ)))) := by ring
      _ = (((Real.log p₁ * Real.log p₂ : ℝ)) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ)) := by
          rw [hex_diff, Complex.ofReal_mul]
  simp_rw [hnorm_term]
  rw [Finset.sum_comm]
  have hcomm_inner :
      (∑ p₁ ∈ P, ∑ a ∈ range q, ∑ p₂ ∈ P,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ))) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ a ∈ range q,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm_inner]
  have horth : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      (∑ a ∈ range q,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ))) =
        (q : ℂ) * (if p₁ % (2 * q) = p₂ % (2 * q) then
          (((Real.log p₁ * Real.log p₂ : ℝ)) : ℂ) else 0) := by
    intro p₁ hp₁ p₂ hp₂
    have ho1 := odd_of_dyadic_prime_subgrid hN hp₁
    have ho2 := odd_of_dyadic_prime_subgrid hN hp₂
    let m₁ : ℕ := p₁ / 2
    let m₂ : ℕ := p₂ / 2
    have hm1_eq : p₁ = 2 * m₁ + 1 := by dsimp only [m₁]; omega
    have hm2_eq : p₂ = 2 * m₂ + 1 := by dsimp only [m₂]; omega
    have harg_m : ∀ a : ℕ,
        (((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ) =
          (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (q : ℝ) := fun a => by
      have hc1 : (p₁ : ℝ) = 2 * (m₁ : ℝ) + 1 := by exact_mod_cast hm1_eq
      have hc2 : (p₂ : ℝ) = 2 * (m₂ : ℝ) + 1 := by exact_mod_cast hm2_eq
      rw [hc1, hc2]; push_cast; field_simp [hqr]; ring
    simp_rw [harg_m, ← Finset.mul_sum, sum_ex_mul_div_mod_aux hq ((m₁ : ℤ) - (m₂ : ℤ))]
    have hdvd_iff : ((q : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ))) ↔ p₁ % (2 * q) = p₂ % (2 * q) := by
      have h := dvd_half_diff_iff_mod_two_mul_eq (m₁ := m₁) (m₂ := m₂) hq
      rwa [← hm1_eq, ← hm2_eq] at h
    by_cases hmod : p₁ % (2 * q) = p₂ % (2 * q)
    · rw [if_pos (hdvd_iff.mpr hmod), if_pos hmod, mul_comm]
    · rw [if_neg (fun h => hmod (hdvd_iff.mp h)), if_neg hmod, mul_zero, mul_zero]
  have hreal_part :
      (∑ p₁ ∈ P, ∑ p₂ ∈ P,
          if p₁ % (2 * q) = p₂ % (2 * q) then Real.log p₁ * Real.log p₂ else 0) =
        ∑ u ∈ range (2 * q), (dyadicPrimeResidueLogSum N (2 * q) u) ^ 2 := by
    have hres : ∀ u ∈ range (2 * q),
        (dyadicPrimeResidueLogSum N (2 * q) u) ^ 2 =
          ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            if p₁ % (2 * q) = u ∧ p₂ % (2 * q) = u then Real.log p₁ * Real.log p₂ else 0 := by
      intro u _
      unfold dyadicPrimeResidueLogSum
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases hu1 : p₁ % (2 * q) = u
      · rw [if_pos hu1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases hu2 : p₂ % (2 * q) = u <;> simp [hu1, hu2]
      · rw [if_neg hu1]
        symm
        refine Finset.sum_eq_zero fun p₂ _ => by simp [hu1]
    symm
    rw [Finset.sum_congr rfl hres, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    have hu_mem : p₁ % (2 * q) ∈ range (2 * q) :=
      mem_range.mpr (Nat.mod_lt p₁ (by omega))
    by_cases hmod : p₁ % (2 * q) = p₂ % (2 * q)
    · rw [if_pos hmod]
      have hite : ∀ u ∈ range (2 * q),
          (if p₁ % (2 * q) = u ∧ p₂ % (2 * q) = u then Real.log p₁ * Real.log p₂ else 0) =
            if u = p₁ % (2 * q) then Real.log p₁ * Real.log p₂ else 0 := by
        intro u _
        by_cases hu : u = p₁ % (2 * q)
        · subst hu; simp [hmod.symm]
        · have hne : ¬ (p₁ % (2 * q) = u ∧ p₂ % (2 * q) = u) := fun h => hu h.1.symm
          rw [if_neg hne, if_neg hu]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (range (2 * q)) (p₁ % (2 * q)),
        if_pos hu_mem]
    · rw [if_neg hmod]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hne : ¬ (p₁ % (2 * q) = u ∧ p₂ % (2 * q) = u) := fun h => hmod (h.1.trans h.2.symm)
      rw [if_neg hne]
  have hsum_orth :
      (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ a ∈ range q,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ))) =
        (q : ℂ) *
          (((∑ p₁ ∈ P, ∑ p₂ ∈ P,
              if p₁ % (2 * q) = p₂ % (2 * q) then Real.log p₁ * Real.log p₂ else 0 : ℝ)) : ℂ) := by
    calc
      (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ a ∈ range q,
          ((Real.log p₁ * Real.log p₂ : ℝ) : ℂ) *
            ex ((((p₁ : ℝ) - (p₂ : ℝ)) * (a : ℝ)) / ((2 * q : ℕ) : ℝ)))
        = ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            (q : ℂ) * (if p₁ % (2 * q) = p₂ % (2 * q) then
              (((Real.log p₁ * Real.log p₂ : ℝ)) : ℂ) else 0) :=
          Finset.sum_congr rfl fun p₁ hp₁ =>
            Finset.sum_congr rfl fun p₂ hp₂ => horth p₁ hp₁ p₂ hp₂
      _ = (q : ℂ) * ∑ p₁ ∈ P, ∑ p₂ ∈ P,
            (if p₁ % (2 * q) = p₂ % (2 * q) then
              (((Real.log p₁ * Real.log p₂ : ℝ)) : ℂ) else 0) := by
          simp_rw [← Finset.mul_sum]
      _ = _ := by
          congr 1
          push_cast
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
          split_ifs <;> simp
  rw [hsum_orth, hreal_part]
  field_simp [hqc]
  push_cast
  rfl

/-! ## §2. Unconditional `q / φ(2q)` Reduced-Residue Major-Arc Energy Amplification -/

private lemma sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ u ∈ S, f u) ^ 2 ≤ (S.card : ℝ) * ∑ u ∈ S, (f u) ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2) =
        2 * (S.card : ℝ) * (∑ u ∈ S, f u ^ 2) - 2 * (∑ u ∈ S, f u) ^ 2 := by
    have hpt : ∀ u ∈ S,
        (∑ v ∈ S, (f u - f v) ^ 2) =
          (S.card : ℝ) * f u ^ 2 + (∑ v ∈ S, f v ^ 2) - 2 * f u * (∑ v ∈ S, f v) := by
      intro u _
      have hv : ∀ v ∈ S, (f u - f v) ^ 2 = (f u ^ 2 + f v ^ 2) - (2 * f u) * f v :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hpull : (∑ u ∈ S, 2 * f u * ∑ v ∈ S, f v) = 2 * (∑ u ∈ S, f u) ^ 2 := by
      have h1 : ∀ u ∈ S, 2 * f u * (∑ v ∈ S, f v) = (2 * ∑ v ∈ S, f v) * f u :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sq]
      ring
    rw [hpull]
    ring
  linarith only [hnn, hexp]

/-- **Unconditional `q / φ(2q)` reduced-residue major-arc energy amplification (`2 q ≤ N`):**
every prime `p ∈ (N, 2 N]` exceeds `2 q` and is therefore coprime to `2 q`, concentrating the
modulo-`2q` distribution onto the `(2 * q).totient` reduced residue classes. -/
theorem sum_norm_sq_subgrid_ge_totient_amplified {N q M : ℕ}
    (hq : 0 < q) (hNq : 2 * q ≤ N) (hM : 0 < M) :
    ((q : ℝ) / (((2 * q).totient : ℕ) : ℝ)) *
        (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) ^ 2 ≤
      ∑ a ∈ range q, ‖dyadicPrimeGridSum (2 * q * M) N (a * M)‖ ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hsub := sum_norm_sq_dyadicPrimeGridSum_subgrid_eq hN2 hq hM
  have hqr_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have htot_pos : (0 : ℝ) < (((2 * q).totient : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  let U := (range (2 * q)).filter (2 * q).Coprime
  have hcard_U : U.card = (2 * q).totient := (Nat.totient_eq_card_coprime (2 * q)).symm
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hcop_of_mem : ∀ p ∈ P, (2 * q).Coprime (p % (2 * q)) := by
    intro p hp
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
    have hp_gt : 2 * q < p := lt_of_le_of_lt hNq (mem_Ioc.mp hmem).1
    have hcop_p : p.Coprime (2 * q) :=
      (hpr.coprime_iff_not_dvd).mpr fun hdvd =>
        not_le_of_gt hp_gt (Nat.le_of_dvd (by omega) hdvd)
    unfold Nat.Coprime at hcop_p ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop_p
  have hsum_U :
      (∑ p ∈ P, Real.log p) = ∑ u ∈ U, dyadicPrimeResidueLogSum N (2 * q) u := by
    have huf : ∀ u ∈ U,
        dyadicPrimeResidueLogSum N (2 * q) u =
          ∑ p ∈ P, if p % (2 * q) = u then Real.log p else 0 := by
      intro u _
      unfold dyadicPrimeResidueLogSum
      rw [Finset.sum_filter]
    symm
    rw [Finset.sum_congr rfl huf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hu_mem : p % (2 * q) ∈ U :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p (by omega)), hcop_of_mem p hp⟩
    have hite : ∀ u ∈ U,
        (if p % (2 * q) = u then Real.log p else 0) =
          if u = p % (2 * q) then Real.log p else 0 := by
      intro u _
      by_cases h : p % (2 * q) = u
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' U (p % (2 * q)), if_pos hu_mem]
  have hcs := sq_sum_le_card_mul_sum_sq_aux U (dyadicPrimeResidueLogSum N (2 * q))
  rw [← hsum_U, hcard_U] at hcs
  have hsub_le :
      (∑ u ∈ U, (dyadicPrimeResidueLogSum N (2 * q) u) ^ 2) ≤
        ∑ u ∈ range (2 * q), (dyadicPrimeResidueLogSum N (2 * q) u) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hdiv_le :
      (1 / (((2 * q).totient : ℕ) : ℝ)) * (∑ p ∈ P, Real.log p) ^ 2 ≤
        (1 / (q : ℝ)) * ∑ a ∈ range q, ‖dyadicPrimeGridSum (2 * q * M) N (a * M)‖ ^ 2 := by
    rw [hsub, one_div, inv_mul_le_iff₀ htot_pos]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub_le htot_pos.le)
  have hm := mul_le_mul_of_nonneg_left hdiv_le hqr_pos.le
  refine le_trans (le_of_eq (by ring)) (hm.trans_eq ?_)
  field_simp [hqr_pos.ne']

/-! ## §3. Exact `50% / 50%` Even/Odd Subgrid Equipartition and `50%`-Density `L²` Obstruction -/

/-- **Exact `50% / 50%` even/odd subgrid energy equipartition (`N ≤ 2 q`):**
when `R' = 2 q` (`M = 2`), distinct primes in `(N, 2 N]` lie in distinct residue classes modulo
`2 q`, forcing both the even rational subgrid `{2 a : a < q}` and the odd complement
`{2 a + 1 : a < q}` to carry `q * ∑_{N < p ≤ 2 N} (log p)²` (each `50%` of the total `L²` energy). -/
theorem even_odd_subgrid_energy_equipartition {N q : ℕ}
    (hN : 2 ≤ N) (hq : 0 < q) (hNq : N ≤ 2 * q) :
    (∑ a ∈ range q, ‖dyadicPrimeGridSum (4 * q) N (2 * a)‖ ^ 2 =
        (q : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) ∧
      (∑ a ∈ range q, ‖dyadicPrimeGridSum (4 * q) N (2 * a + 1)‖ ^ 2 =
        (q : ℝ) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2) := by
  let P := (Ioc N (2 * N)).filter Nat.Prime
  have hqr_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  -- First evaluate the even subgrid `{2 a : a < q}` via `sum_norm_sq_dyadicPrimeGridSum_subgrid_eq` at `M = 2`.
  have hsub := sum_norm_sq_dyadicPrimeGridSum_subgrid_eq hN hq (M := 2) (by norm_num)
  have h4q : 2 * q * 2 = 4 * q := by omega
  have h2a : ∀ a : ℕ, a * 2 = 2 * a := fun a => Nat.mul_comm a 2
  rw [h4q] at hsub
  simp_rw [h2a] at hsub
  have hinj_mod : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % (2 * q) = p₂ % (2 * q) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hmod
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ioc.mp (mem_filter.mp hp₁).1
    obtain ⟨h2_lo, h2_hi⟩ := mem_Ioc.mp (mem_filter.mp hp₂).1
    have hd1 := Nat.div_add_mod p₁ (2 * q)
    have hd2 := Nat.div_add_mod p₂ (2 * q)
    rw [hmod] at hd1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv_lt : p₁ / (2 * q) < p₂ / (2 * q) := by
        by_contra hge
        have hle_div : p₂ / (2 * q) ≤ p₁ / (2 * q) := Nat.le_of_not_lt hge
        have hmul_le := Nat.mul_le_mul_left (2 * q) hle_div
        omega
      have hdiff_ge : 2 * q ≤ p₂ - p₁ := by
        have hmul_ge : 2 * q * (p₁ / (2 * q) + 1) ≤ 2 * q * (p₂ / (2 * q)) :=
          Nat.mul_le_mul_left (2 * q) hdiv_lt
        rw [Nat.mul_add, Nat.mul_one] at hmul_ge
        omega
      omega
    · have hdiv_lt : p₂ / (2 * q) < p₁ / (2 * q) := by
        by_contra hge
        have hle_div : p₁ / (2 * q) ≤ p₂ / (2 * q) := Nat.le_of_not_lt hge
        have hmul_le := Nat.mul_le_mul_left (2 * q) hle_div
        omega
      have hdiff_ge : 2 * q ≤ p₁ - p₂ := by
        have hmul_ge : 2 * q * (p₂ / (2 * q) + 1) ≤ 2 * q * (p₁ / (2 * q)) :=
          Nat.mul_le_mul_left (2 * q) hdiv_lt
        rw [Nat.mul_add, Nat.mul_one] at hmul_ge
        omega
      omega
  have hdiag_res :
      ∑ u ∈ range (2 * q), (dyadicPrimeResidueLogSum N (2 * q) u) ^ 2 =
        ∑ p ∈ P, (Real.log p) ^ 2 := by
    have hres_sq : ∀ u ∈ range (2 * q),
        (dyadicPrimeResidueLogSum N (2 * q) u) ^ 2 =
          ∑ p ∈ P.filter (fun p => p % (2 * q) = u), (Real.log p) ^ 2 := by
      intro u _
      unfold dyadicPrimeResidueLogSum
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      have hp₁_P : p₁ ∈ P := (mem_filter.mp hp₁).1
      have hp₁_u : p₁ % (2 * q) = u := (mem_filter.mp hp₁).2
      have hrow : ∀ p₂ ∈ P.filter (fun p => p % (2 * q) = u),
          Real.log p₁ * Real.log p₂ = if p₂ = p₁ then (Real.log p₁) ^ 2 else 0 := by
        intro p₂ hp₂
        have heq := hinj_mod p₂ (mem_filter.mp hp₂).1 p₁ hp₁_P ((mem_filter.mp hp₂).2.trans hp₁_u.symm)
        subst heq
        rw [if_pos rfl, sq]
      rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq' _ p₁, if_pos hp₁]
    rw [Finset.sum_congr rfl hres_sq]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hu_mem : p % (2 * q) ∈ range (2 * q) := mem_range.mpr (Nat.mod_lt p (by omega))
    have hite : ∀ u ∈ range (2 * q),
        (if p % (2 * q) = u then (Real.log p) ^ 2 else 0) =
          if u = p % (2 * q) then (Real.log p) ^ 2 else 0 := by
      intro u _
      by_cases h : p % (2 * q) = u
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (range (2 * q)) (p % (2 * q)), if_pos hu_mem]
  rw [hdiag_res] at hsub
  have heven :
      ∑ a ∈ range q, ‖dyadicPrimeGridSum (4 * q) N (2 * a)‖ ^ 2 =
        (q : ℝ) * ∑ p ∈ P, (Real.log p) ^ 2 := by
    rw [← hsub]
    field_simp [hqr_pos.ne']
  -- Subtract `heven` from the full half-grid Parseval sum on `range (2 * q)`.
  have hfull := sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid (R' := 2 * q) hN
    (by omega) (by omega)
  rw [show 2 * (2 * q) = 4 * q by omega] at hfull
  have h2qr_ne : (((2 * q : ℕ) : ℝ)) ≠ 0 := by positivity
  have hfull_mul :
      ∑ r ∈ range (2 * q), ‖dyadicPrimeGridSum (4 * q) N r‖ ^ 2 =
        2 * (q : ℝ) * ∑ p ∈ P, (Real.log p) ^ 2 := by
    have hm :
        (((2 * q : ℕ) : ℝ)) *
            ((1 / ((2 * q : ℕ) : ℝ)) *
              ∑ r ∈ range (2 * q), ‖dyadicPrimeGridSum (4 * q) N r‖ ^ 2) =
          (((2 * q : ℕ) : ℝ)) * ∑ p ∈ P, (Real.log p) ^ 2 :=
      congrArg (fun x => (((2 * q : ℕ) : ℝ)) * x) hfull
    rw [← mul_assoc, mul_one_div_cancel h2qr_ne, one_mul] at hm
    rw [hm]; push_cast; ring
  have hsplit_gen : ∀ (f : ℕ → ℝ) (m : ℕ),
      ∑ r ∈ range (2 * m), f r =
        (∑ a ∈ range m, f (2 * a)) + (∑ a ∈ range m, f (2 * a + 1)) := by
    intro f m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (n := k), Finset.sum_range_succ (n := k)]
        ring
  have hsplit_2q := hsplit_gen (fun r => ‖dyadicPrimeGridSum (4 * q) N r‖ ^ 2) q
  exact ⟨heven, by linarith only [hfull_mul, hsplit_2q, heven]⟩

/-- **`50%`-density periodic rational major-arc single-target `L²` obstruction (`N ≤ 2 q`):**
even when the even rational subgrid `{r < 2 q : r % 2 = 0}` occupies `50%` of the entire half-grid,
it captures `50%` (not strictly `> 50%`) of the `L²` energy, so single-target minor-arc `L²`
domination fails at every target `K ∈ ℕ`. -/
theorem even_subgrid_minorArc_l2_obstruction {N q : ℕ}
    (hN : 2 ≤ N) (hq : 0 < q) (hNq : N ≤ 2 * q) (K : ℕ) :
    (∑ r ∈ (range (2 * q)).filter (fun r => r % 2 = 0),
        dyadicPrimeGridSum (4 * q) N r ^ 2 *
          ex (-((K : ℝ) * (r : ℝ) / ((2 * q : ℕ) : ℝ)))).re ≤
      ∑ r ∈ (range (2 * q)).filter (fun r => ¬ (r % 2 = 0)),
        ‖dyadicPrimeGridSum (4 * q) N r‖ ^ 2 := by
  obtain ⟨heven, hodd⟩ := even_odd_subgrid_energy_equipartition hN hq hNq
  have heven_eq :
      ∑ r ∈ (range (2 * q)).filter (fun r => r % 2 = 0),
          ‖dyadicPrimeGridSum (4 * q) N r‖ ^ 2 =
        ∑ a ∈ range q, ‖dyadicPrimeGridSum (4 * q) N (2 * a)‖ ^ 2 := by
    refine Finset.sum_bij' (fun r _ => r / 2) (fun a _ => 2 * a)
      (fun r hr => ?_) (fun a ha => ?_) (fun r hr => ?_) (fun a _ => ?_) (fun r hr => ?_)
    · have hr_lt := mem_range.mp (mem_filter.mp hr).1
      rw [mem_range]; omega
    · have ha_lt := mem_range.mp ha
      rw [mem_filter, mem_range]; omega
    · have hmod := (mem_filter.mp hr).2; omega
    · omega
    · have hmod := (mem_filter.mp hr).2
      rw [show 2 * (r / 2) = r by omega]
  have hfull_eq :
      ∑ r ∈ range (2 * q), ‖dyadicPrimeGridSum (4 * q) N r‖ ^ 2 =
        (∑ a ∈ range q, ‖dyadicPrimeGridSum (4 * q) N (2 * a)‖ ^ 2) +
          (∑ a ∈ range q, ‖dyadicPrimeGridSum (4 * q) N (2 * a + 1)‖ ^ 2) := by
    have hfull := sum_norm_sq_dyadicPrimeGridSum_minimal_halfGrid (R' := 2 * q) hN
      (by omega) (by omega)
    rw [show 2 * (2 * q) = 4 * q by omega] at hfull
    have h2qr_ne : (((2 * q : ℕ) : ℝ)) ≠ 0 := by positivity
    have hm :
        (((2 * q : ℕ) : ℝ)) *
            ((1 / ((2 * q : ℕ) : ℝ)) *
              ∑ r ∈ range (2 * q), ‖dyadicPrimeGridSum (4 * q) N r‖ ^ 2) =
          (((2 * q : ℕ) : ℝ)) * ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 :=
      congrArg (fun x => (((2 * q : ℕ) : ℝ)) * x) hfull
    rw [← mul_assoc, mul_one_div_cancel h2qr_ne, one_mul] at hm
    rw [hm]; push_cast; linarith only [heven, hodd]
  by_contra hlt
  rw [not_le] at hlt
  have hhalf := minorArc_l2_domination_requires_half_energy (range (2 * q))
    (fun r => r % 2 = 0)
    (dyadicPrimeGridSum (4 * q) N)
    (fun r => ex (-((K : ℝ) * (r : ℝ) / ((2 * q : ℕ) : ℝ))))
    (fun _ _ => (norm_ex _).le) hlt
  linarith only [hhalf, heven_eq, hfull_eq, heven, hodd]

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_dyadicPrimeGridSum_subgrid_eq
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.sum_norm_sq_subgrid_ge_totient_amplified
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.even_odd_subgrid_energy_equipartition
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.even_subgrid_minorArc_l2_obstruction

