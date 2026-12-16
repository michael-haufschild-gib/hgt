import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic

/-!
# Common-Cofactor Maximal Transfer, Simultaneous GCD-Gram Energy, and Reduced-Modulus Stratum Law

This module establishes the finite root-energy and outer-support algebra for auxiliary divisor-mark
families over a common cofactor `1 ≤ h ≤ H`:

1. **Root-maximal common-cofactor Cauchy–divisor transfer**
   (`pow_four_sum_max_commonCofactor_le`, `sum_max_commonCofactor_le`):
   for `H, Q ≥ 1`, `|u(h)| ≤ 1`, and `T^*(q) = max_{0 ≤ t ≤ H} ‖∑_{1 ≤ h ≤ t, q ∣ h} u(h) S(h)‖`,
   `(∑_{1 ≤ q ≤ Q} T^*(q))^4 ≤ (H L_Q)^2 E E_2` and
   `∑_{1 ≤ q ≤ Q} T^*(q) ≤ (H L_Q)^(1 / 2) (E E_2)^(1 / 4)` unconditionally.

2. **Simultaneous GCD-Gram decomposition and positive shared-label remainder**
   (`simultaneousRootEnergy_eq_gcd_gram`, `simultaneousRootEnergy_eq_main_add_remainder`,
   `sharedLabelRemainder_nonneg`, `sharedLabelRemainder_eq_offCoprime_gram`,
   `unweighted_gram_diff_le_tau_mul_tau`, `linearWeight_gram_diff_prime`):
   `∑_{1 ≤ q ≤ Q} w(q) ‖S_q‖^2 = ∑_{a, b ∈ A} D_w(h gcd(a, b)) Re(c(a) conj(c(b))) = D_w(h) ‖S‖^2 + R_w`,
   with `R_w ≥ 0` supported strictly on non-coprime label pairs `gcd(a, b) > 1`, divisor bound
   `D_1(h gcd(a, b)) - D_1(h) ≤ τ(h) τ(gcd(a, b))` for unit weight, and linear growth `p` under
   `w(q) = q` at `h = 1` and prime `p ≤ Q`.

3. **Reduced-modulus GCD-stratified outer-support transfer and terminal `H / q` counterexample**
   (`sharedLabelInnerSum_eq_gcd_strata`, `sq_sum_sharedLabelRoot_le_gcd_stratified`,
   `exists_terminal_labels_violating_naive_outer_support`):
   partitioning `a ∈ A` by `j = gcd(q, a) ∈ q.divisors` reduces `q ∣ a h` to `(q / j) ∣ h` with
   outer support `⌊H / (q / j)⌋ ≤ H j / q`, giving a valid `j`-weighted stratum Cauchy transfer,
   whereas the naive `H / q` outer-support bound fails strictly on `[M + 1, 2 M]` for every `M ≥ 2`.

4. **Orthogonal matched-block pinching contraction** (`norm_sq_matchedBlockPinching_le`):
   pinching a matrix `K` across pairwise disjoint row blocks `R_g` and pairwise disjoint column
   blocks `C_g` preserves its `ℓ^2 → ℓ^2` operator-norm bound.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Elementary Finite Cauchy–Schwarz and Multiples Helpers -/

private lemma sq_sum_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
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

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := sq_sum_mul_le s (fun _ => (1 : ℝ)) f
  simpa [one_mul, Finset.sum_const, nsmul_eq_mul] using h

private lemma card_Icc_dvd_le_div (H r : ℕ) (hr : 0 < r) :
    (((Finset.Icc 1 H).filter (fun h => r ∣ h)).card : ℝ) ≤ (H : ℝ) / (r : ℝ) := by
  have hcard : ((Finset.Icc 1 H).filter (fun h => r ∣ h)).card ≤ H / r := by
    have hbij : ((Finset.Icc 1 H).filter (fun h => r ∣ h)).card =
        (Finset.Icc 1 (H / r)).card := by
      refine Finset.card_bij (fun h _ => h / r) ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_Icc] at hh
        rcases hh with ⟨⟨hh1, hhH⟩, hrh⟩
        have hq1 : 1 ≤ h / r := Nat.div_pos (Nat.le_of_dvd hh1 hrh) hr
        exact Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right hhH⟩
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hh₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hh₂).2, heq]
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨r * k, ?_, Nat.mul_div_cancel_left k hr⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr hk.1, ?_⟩,
          dvd_mul_right r k⟩
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hr).mp hk.2
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [le_div_iff₀ hrR]
  have hnat : ((Finset.Icc 1 H).filter (fun h => r ∣ h)).card * r ≤ H :=
    (Nat.mul_le_mul_right r hcard).trans (Nat.div_mul_le_self H r)
  exact_mod_cast hnat

/-! ## §2. Root-Maximal Common-Cofactor Cauchy–Divisor Transfer -/

/-- Partial common-cofactor sum `T(q, t) = ∑_{1 ≤ h ≤ t, q ∣ h} u(h) S(h)`. -/
def commonCofactorPartialSum (u S : ℕ → ℂ) (q t : ℕ) : ℂ :=
  ∑ h ∈ (Finset.Icc 1 t).filter (fun h => q ∣ h), u h * S h

/-- Maximal common-cofactor root sum `T^*(q) = max_{0 ≤ t ≤ H} ‖T(q, t)‖`. -/
def commonCofactorMaximalSum (u S : ℕ → ℂ) (H q : ℕ) : ℝ :=
  (Finset.Icc 0 H).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le H))
    (fun t => ‖commonCofactorPartialSum u S q t‖)

/-- Unweighted common-cofactor energy `E = ∑_{1 ≤ h ≤ H} ‖S(h)‖^2`. -/
def commonCofactorEnergy (S : ℕ → ℂ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H, ‖S h‖ ^ 2

/-- Divisor-squared common-cofactor energy `E_2 = ∑_{1 ≤ h ≤ H} τ(h)^2 ‖S(h)‖^2`. -/
def commonCofactorDivisorSqEnergy (S : ℕ → ℂ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) ^ 2 * ‖S h‖ ^ 2

/-- Truncated harmonic factor `L_Q = ∑_{1 ≤ q ≤ min(Q, H)} 1 / q`. -/
def commonCofactorHarmonic (H Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (min Q H), 1 / (q : ℝ)

private lemma commonCofactorMaximalSum_nonneg (u S : ℕ → ℂ) (H q : ℕ) :
    0 ≤ commonCofactorMaximalSum u S H q := by
  have h0 : (0 : ℕ) ∈ Finset.Icc 0 H := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le H⟩
  exact (norm_nonneg _).trans (Finset.le_sup' (fun t => ‖commonCofactorPartialSum u S q t‖) h0)

private lemma commonCofactorMaximalSum_eq_zero_of_gt {u S : ℕ → ℂ} {H q : ℕ} (hq : H < q) :
    commonCofactorMaximalSum u S H q = 0 := by
  apply le_antisymm _ (commonCofactorMaximalSum_nonneg u S H q)
  refine Finset.sup'_le _ _ fun t ht => ?_
  have htH : t ≤ H := (Finset.mem_Icc.mp ht).2
  have hempty : (Finset.Icc 1 t).filter (fun h => q ∣ h) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun h hh hqh => ?_
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hht⟩
    have hle : q ≤ h := Nat.le_of_dvd hh1 hqh
    omega
  unfold commonCofactorPartialSum
  rw [hempty, Finset.sum_empty, norm_zero]

private lemma sq_commonCofactorMaximalSum_le {u S : ℕ → ℂ} {H q : ℕ}
    (hu : ∀ h ∈ Finset.Icc 1 H, ‖u h‖ ≤ 1) (hq : 1 ≤ q) :
    commonCofactorMaximalSum u S H q ^ 2 ≤
      ((H : ℝ) / (q : ℝ)) * ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2 := by
  have hB_nn : 0 ≤ ((H : ℝ) / (q : ℝ)) *
      ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmax_le : commonCofactorMaximalSum u S H q ≤
      Real.sqrt (((H : ℝ) / (q : ℝ)) *
        ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2) := by
    refine Finset.sup'_le _ _ fun t ht => ?_
    have htH : t ≤ H := (Finset.mem_Icc.mp ht).2
    have hsub : (Finset.Icc 1 t).filter (fun h => q ∣ h) ⊆
        (Finset.Icc 1 H).filter (fun h => q ∣ h) := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hhI, hqh⟩
      rcases Finset.mem_Icc.mp hhI with ⟨hh1, hht⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, hht.trans htH⟩, hqh⟩
    have hpt : ‖commonCofactorPartialSum u S q t‖ ^ 2 ≤
        ((H : ℝ) / (q : ℝ)) * ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2 := by
      unfold commonCofactorPartialSum
      have h1 : ‖∑ h ∈ (Finset.Icc 1 t).filter (fun h => q ∣ h), u h * S h‖ ≤
          ∑ h ∈ (Finset.Icc 1 t).filter (fun h => q ∣ h), ‖S h‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
        rw [norm_mul]
        have hhH : h ∈ Finset.Icc 1 H := (Finset.mem_filter.mp (hsub hh)).1
        calc
          ‖u h‖ * ‖S h‖ ≤ 1 * ‖S h‖ :=
            mul_le_mul_of_nonneg_right (hu h hhH) (norm_nonneg _)
          _ = ‖S h‖ := one_mul _
      have hsq : ‖∑ h ∈ (Finset.Icc 1 t).filter (fun h => q ∣ h), u h * S h‖ ^ 2 ≤
          (∑ h ∈ (Finset.Icc 1 t).filter (fun h => q ∣ h), ‖S h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine hsq.trans ?_
      refine (sq_sum_le_card_mul_sum_sq _ _).trans ?_
      have hcard_le : ((((Finset.Icc 1 t).filter (fun h => q ∣ h)).card : ℝ)) ≤
          (H : ℝ) / (q : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hsub :
          (((Finset.Icc 1 t).filter (fun h => q ∣ h)).card : ℝ) ≤ _).trans
          (card_Icc_dvd_le_div H q hq)
      have hsum_le : (∑ h ∈ (Finset.Icc 1 t).filter (fun h => q ∣ h), ‖S h‖ ^ 2) ≤
          ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      exact mul_le_mul hcard_le hsum_le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    exact Real.le_sqrt_of_sq_le hpt
  calc
    commonCofactorMaximalSum u S H q ^ 2
      ≤ (Real.sqrt (((H : ℝ) / (q : ℝ)) *
          ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (commonCofactorMaximalSum_nonneg u S H q) hmax_le 2
    _ = ((H : ℝ) / (q : ℝ)) *
          ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2 :=
        Real.sq_sqrt hB_nn

/-- **Polynomial Form of the Root-Maximal Common-Cofactor Transfer:**
`(∑_{1 ≤ q ≤ Q} T^*(q))^4 ≤ (H L_Q)^2 E E_2` unconditionally. -/
theorem pow_four_sum_max_commonCofactor_le {u S : ℕ → ℂ} {H Q : ℕ}
    (hu : ∀ h ∈ Finset.Icc 1 H, ‖u h‖ ≤ 1) :
    (∑ q ∈ Finset.Icc 1 Q, commonCofactorMaximalSum u S H q) ^ 4 ≤
      ((H : ℝ) * commonCofactorHarmonic H Q) ^ 2 *
        commonCofactorEnergy S H * commonCofactorDivisorSqEnergy S H := by
  have htrunc :
      (∑ q ∈ Finset.Icc 1 Q, commonCofactorMaximalSum u S H q) =
        ∑ q ∈ Finset.Icc 1 (min Q H), commonCofactorMaximalSum u S H q := by
    symm
    refine Finset.sum_subset (fun q hq => ?_) (fun q hq hnot => ?_)
    · rcases Finset.mem_Icc.mp hq with ⟨hq1, hqm⟩
      exact Finset.mem_Icc.mpr ⟨hq1, hqm.trans (Nat.min_le_left Q H)⟩
    · rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
      have hgt : H < q := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨hq1, le_min hqQ (not_lt.mp hle)⟩)
      exact commonCofactorMaximalSum_eq_zero_of_gt hgt
  rw [htrunc]
  let Qset := Finset.Icc 1 (min Q H)
  let Eq : ℕ → ℝ := fun q => ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2
  have hEq_nn : ∀ q : ℕ, 0 ≤ Eq q := fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm_le : ∀ q ∈ Qset,
      commonCofactorMaximalSum u S H q ≤
        Real.sqrt ((H : ℝ) / (q : ℝ)) * Real.sqrt (Eq q) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (H : ℝ) / (q : ℝ))]
    exact Real.le_sqrt_of_sq_le (sq_commonCofactorMaximalSum_le hu hq1)
  have hsum_nn : 0 ≤ ∑ q ∈ Qset, commonCofactorMaximalSum u S H q :=
    Finset.sum_nonneg fun q _ => commonCofactorMaximalSum_nonneg u S H q
  have hstep1 :
      (∑ q ∈ Qset, commonCofactorMaximalSum u S H q) ^ 2 ≤
        ((H : ℝ) * commonCofactorHarmonic H Q) *
          ∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) * ‖S h‖ ^ 2 := by
    have hle1 : (∑ q ∈ Qset, commonCofactorMaximalSum u S H q) ≤
        ∑ q ∈ Qset, Real.sqrt ((H : ℝ) / (q : ℝ)) * Real.sqrt (Eq q) :=
      Finset.sum_le_sum hterm_le
    refine (pow_le_pow_left₀ hsum_nn hle1 2).trans ?_
    refine (sq_sum_mul_le Qset (fun q => Real.sqrt ((H : ℝ) / (q : ℝ)))
      (fun q => Real.sqrt (Eq q))).trans ?_
    have hA : (∑ q ∈ Qset, (Real.sqrt ((H : ℝ) / (q : ℝ))) ^ 2) =
        (H : ℝ) * commonCofactorHarmonic H Q := by
      unfold commonCofactorHarmonic
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      rw [Real.sq_sqrt (by positivity), mul_one_div]
    have hB : (∑ q ∈ Qset, (Real.sqrt (Eq q)) ^ 2) ≤
        ∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) * ‖S h‖ ^ 2 := by
      have hsq_Eq : (∑ q ∈ Qset, (Real.sqrt (Eq q)) ^ 2) = ∑ q ∈ Qset, Eq q :=
        Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hEq_nn q)
      rw [hsq_Eq]
      dsimp only [Eq]
      calc
        (∑ q ∈ Qset, ∑ h ∈ (Finset.Icc 1 H).filter (fun h => q ∣ h), ‖S h‖ ^ 2)
          = ∑ q ∈ Qset, ∑ h ∈ Finset.Icc 1 H, if q ∣ h then ‖S h‖ ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun q _ => Finset.sum_filter _ _
        _ = ∑ h ∈ Finset.Icc 1 H, ∑ q ∈ Qset, if q ∣ h then ‖S h‖ ^ 2 else 0 :=
              Finset.sum_comm
        _ ≤ ∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) * ‖S h‖ ^ 2 := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hh_pos : 0 < h := (Finset.mem_Icc.mp hh).1
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hsub_div : Qset.filter (fun q => q ∣ h) ⊆ h.divisors := by
                intro q hq
                exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hh_pos.ne'⟩
              exact_mod_cast Finset.card_le_card hsub_div
    rw [hA]
    exact mul_le_mul_of_nonneg_left hB
      (mul_nonneg (Nat.cast_nonneg H)
        (Finset.sum_nonneg fun q _ => by positivity))
  have hstep2 :
      (∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) * ‖S h‖ ^ 2) ^ 2 ≤
        commonCofactorEnergy S H * commonCofactorDivisorSqEnergy S H := by
    have hcs := sq_sum_mul_le (Finset.Icc 1 H)
      (fun h => ‖S h‖) (fun h => (h.divisors.card : ℝ) * ‖S h‖)
    have hrew :
        (∑ h ∈ Finset.Icc 1 H, ‖S h‖ * ((h.divisors.card : ℝ) * ‖S h‖)) =
          ∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) * ‖S h‖ ^ 2 :=
      Finset.sum_congr rfl fun h _ => by ring
    have hE2 :
        (∑ h ∈ Finset.Icc 1 H, ((h.divisors.card : ℝ) * ‖S h‖) ^ 2) =
          commonCofactorDivisorSqEnergy S H :=
      Finset.sum_congr rfl fun h _ => by ring
    rw [hrew, hE2] at hcs
    exact hcs
  calc
    (∑ q ∈ Qset, commonCofactorMaximalSum u S H q) ^ 4
      = ((∑ q ∈ Qset, commonCofactorMaximalSum u S H q) ^ 2) ^ 2 := by ring
    _ ≤ (((H : ℝ) * commonCofactorHarmonic H Q) *
          ∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) * ‖S h‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    _ = ((H : ℝ) * commonCofactorHarmonic H Q) ^ 2 *
          (∑ h ∈ Finset.Icc 1 H, (h.divisors.card : ℝ) * ‖S h‖ ^ 2) ^ 2 := by ring
    _ ≤ ((H : ℝ) * commonCofactorHarmonic H Q) ^ 2 *
          (commonCofactorEnergy S H * commonCofactorDivisorSqEnergy S H) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
    _ = ((H : ℝ) * commonCofactorHarmonic H Q) ^ 2 *
          commonCofactorEnergy S H * commonCofactorDivisorSqEnergy S H := by ring

/-- **Fractional Exponent Form of the Root-Maximal Common-Cofactor Transfer:**
`∑_{1 ≤ q ≤ Q} T^*(q) ≤ (H L_Q)^(1 / 2) (E E_2)^(1 / 4)` unconditionally. -/
theorem sum_max_commonCofactor_le {u S : ℕ → ℂ} {H Q : ℕ}
    (hu : ∀ h ∈ Finset.Icc 1 H, ‖u h‖ ≤ 1) :
    (∑ q ∈ Finset.Icc 1 Q, commonCofactorMaximalSum u S H q) ≤
      ((H : ℝ) * commonCofactorHarmonic H Q) ^ (1 / 2 : ℝ) *
        (commonCofactorEnergy S H * commonCofactorDivisorSqEnergy S H) ^ (1 / 4 : ℝ) := by
  let Lsum := ∑ q ∈ Finset.Icc 1 Q, commonCofactorMaximalSum u S H q
  let A := (H : ℝ) * commonCofactorHarmonic H Q
  let B := commonCofactorEnergy S H * commonCofactorDivisorSqEnergy S H
  have hL_nn : 0 ≤ Lsum :=
    Finset.sum_nonneg fun q _ => commonCofactorMaximalSum_nonneg u S H q
  have hA_nn : 0 ≤ A :=
    mul_nonneg (Nat.cast_nonneg H) (Finset.sum_nonneg fun _ _ => by positivity)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpow4 : Lsum ^ (4 : ℕ) ≤ A ^ (2 : ℕ) * B := by
    have h := pow_four_sum_max_commonCofactor_le (u := u) (S := S) (H := H) (Q := Q) hu
    dsimp only [Lsum, A, B]
    linarith
  have hrpow := Real.rpow_le_rpow (pow_nonneg hL_nn 4) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hLHS : (Lsum ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = Lsum := by
    rw [← Real.rpow_natCast Lsum 4, ← Real.rpow_mul hL_nn]
    norm_num
  have hRHS : (A ^ (2 : ℕ) * B) ^ (1 / 4 : ℝ) = A ^ (1 / 2 : ℝ) * B ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (sq_nonneg A) hB_nn, ← Real.rpow_natCast A 2, ← Real.rpow_mul hA_nn]
    norm_num
  rwa [hLHS, hRHS] at hrpow

/-! ## §3. Simultaneous GCD-Gram Decomposition and Shared-Label Quadratic Form -/

/-- Truncated weighted divisor sum `D_w(Q, t) = ∑_{1 ≤ q ≤ Q, q ∣ t} w(q)`. -/
def weightedDivisorTrunc (w : ℕ → ℝ) (Q t : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q ∣ t), w q

/-- Modulus-dependent auxiliary-label inner sum `S_q = ∑_{a ∈ A, q ∣ a h} c(a)`. -/
def modulusLabelSum (A : Finset ℕ) (c : ℕ → ℂ) (h q : ℕ) : ℂ :=
  ∑ a ∈ A.filter (fun a => q ∣ a * h), c a

/-- Weighted simultaneous root energy `∑_{1 ≤ q ≤ Q} w(q) ‖S_q‖^2`. -/
def simultaneousRootEnergy (A : Finset ℕ) (c : ℕ → ℂ) (w : ℕ → ℝ) (h Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, w q * ‖modulusLabelSum A c h q‖ ^ 2

/-- Shared-label remainder quadratic form `R_w = ∑_{1 ≤ q ≤ Q, ¬(q ∣ h)} w(q) ‖S_q‖^2`. -/
def sharedLabelRemainder (A : Finset ℕ) (c : ℕ → ℂ) (w : ℕ → ℝ) (h Q : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ q ∣ h), w q * ‖modulusLabelSum A c h q‖ ^ 2

private lemma norm_sq_sum_eq_double_re' {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * star (f j)).re := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hsq, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

/-- **Simultaneous GCD-Gram Energy Identity:**
`∑_{1 ≤ q ≤ Q} w(q) ‖S_q‖^2 = ∑_{a ∈ A} ∑_{b ∈ A} D_w(Q, h gcd(a, b)) Re(c(a) conj(c(b)))`. -/
theorem simultaneousRootEnergy_eq_gcd_gram
    (A : Finset ℕ) (c : ℕ → ℂ) (w : ℕ → ℝ) (h Q : ℕ) :
    simultaneousRootEnergy A c w h Q =
      ∑ a ∈ A, ∑ b ∈ A, weightedDivisorTrunc w Q (h * Nat.gcd a b) * (c a * star (c b)).re := by
  unfold simultaneousRootEnergy modulusLabelSum weightedDivisorTrunc
  have hexpand : ∀ q ∈ Finset.Icc 1 Q,
      w q * ‖∑ a ∈ A.filter (fun a => q ∣ a * h), c a‖ ^ 2 =
        ∑ a ∈ A, ∑ b ∈ A,
          if q ∣ h * Nat.gcd a b then w q * (c a * star (c b)).re else 0 := by
    intro q _
    rw [norm_sq_sum_eq_double_re', Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hqa : q ∣ a * h
    · rw [if_pos hqa, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hdvd_iff : (q ∣ a * h ∧ q ∣ b * h) ↔ q ∣ h * Nat.gcd a b := by
        rw [← Nat.dvd_gcd_iff, mul_comm a h, mul_comm b h, Nat.gcd_mul_left]
      by_cases hqb : q ∣ b * h
      · rw [if_pos hqb, if_pos (hdvd_iff.mp ⟨hqa, hqb⟩)]
      · rw [if_neg hqb, if_neg (fun h' => hqb (hdvd_iff.mpr h').2)]
    · rw [if_neg hqa, mul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => if_neg fun h' => hqa ?_
      have hdvd_iff : (q ∣ a * h ∧ q ∣ b * h) ↔ q ∣ h * Nat.gcd a b := by
        rw [← Nat.dvd_gcd_iff, mul_comm a h, mul_comm b h, Nat.gcd_mul_left]
      exact (hdvd_iff.mpr h').1
  calc
    ∑ q ∈ Finset.Icc 1 Q, w q * ‖∑ a ∈ A.filter (fun a => q ∣ a * h), c a‖ ^ 2
      = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A, ∑ b ∈ A,
          if q ∣ h * Nat.gcd a b then w q * (c a * star (c b)).re else 0 :=
        Finset.sum_congr rfl hexpand
    _ = ∑ a ∈ A, ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ A,
          if q ∣ h * Nat.gcd a b then w q * (c a * star (c b)).re else 0 :=
        Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ q ∈ Finset.Icc 1 Q,
          if q ∣ h * Nat.gcd a b then w q * (c a * star (c b)).re else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ A,
          (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q ∣ h * Nat.gcd a b), w q) *
            (c a * star (c b)).re := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_mul]

/-- **Main-plus-Remainder Simultaneous Root Energy Split:**
`∑_{1 ≤ q ≤ Q} w(q) ‖S_q‖^2 = D_w(Q, h) ‖∑_{a ∈ A} c(a)‖^2 + R_w`. -/
theorem simultaneousRootEnergy_eq_main_add_remainder
    (A : Finset ℕ) (c : ℕ → ℂ) (w : ℕ → ℝ) (h Q : ℕ) :
    simultaneousRootEnergy A c w h Q =
      weightedDivisorTrunc w Q h * ‖∑ a ∈ A, c a‖ ^ 2 +
        sharedLabelRemainder A c w h Q := by
  unfold simultaneousRootEnergy weightedDivisorTrunc sharedLabelRemainder
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Q) (fun q => q ∣ h)]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqh : q ∣ h := (Finset.mem_filter.mp hq).2
  have hfilt : A.filter (fun a => q ∣ a * h) = A :=
    Finset.filter_eq_self.mpr fun a _ => dvd_mul_of_dvd_right hqh a
  unfold modulusLabelSum
  rw [hfilt]

/-- Nonnegativity of the shared-label remainder quadratic form `R_w` under nonnegative modulus
weights `w(q) ≥ 0`. -/
theorem sharedLabelRemainder_nonneg
    (A : Finset ℕ) (c : ℕ → ℂ) {w : ℕ → ℝ} (h Q : ℕ)
    (hw : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ w q) :
    0 ≤ sharedLabelRemainder A c w h Q := by
  unfold sharedLabelRemainder
  refine Finset.sum_nonneg fun q hq => ?_
  exact mul_nonneg (hw q (Finset.mem_filter.mp hq).1) (sq_nonneg _)

/-- **Coprime Annihilation of the Shared-Label Remainder:**
every label pair `(a, b) ∈ A × A` with `gcd(a, b) = 1` vanishes from `R_w`, leaving only
non-coprime pairs `gcd(a, b) > 1`. -/
theorem sharedLabelRemainder_eq_offCoprime_gram
    {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) (c : ℕ → ℂ) (w : ℕ → ℝ) (h Q : ℕ) :
    sharedLabelRemainder A c w h Q =
      ∑ a ∈ A, ∑ b ∈ A.filter (fun b => 1 < Nat.gcd a b),
        (weightedDivisorTrunc w Q (h * Nat.gcd a b) - weightedDivisorTrunc w Q h) *
          (c a * star (c b)).re := by
  have hsplit := simultaneousRootEnergy_eq_main_add_remainder A c w h Q
  have hgram := simultaneousRootEnergy_eq_gcd_gram A c w h Q
  have hmain_gram :
      weightedDivisorTrunc w Q h * ‖∑ a ∈ A, c a‖ ^ 2 =
        ∑ a ∈ A, ∑ b ∈ A, weightedDivisorTrunc w Q h * (c a * star (c b)).re := by
    rw [norm_sq_sum_eq_double_re', Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  have hR_all :
      sharedLabelRemainder A c w h Q =
        ∑ a ∈ A, ∑ b ∈ A,
          (weightedDivisorTrunc w Q (h * Nat.gcd a b) - weightedDivisorTrunc w Q h) *
            (c a * star (c b)).re := by
    have hdiff : sharedLabelRemainder A c w h Q =
        simultaneousRootEnergy A c w h Q - weightedDivisorTrunc w Q h * ‖∑ a ∈ A, c a‖ ^ 2 := by
      linarith [hsplit]
    rw [hdiff, hgram, hmain_gram, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hR_all]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (hA a ha)
  by_cases hgt : 1 < Nat.gcd a b
  · rw [if_pos hgt]
  · rw [if_neg hgt]
    have hg1 : Nat.gcd a b = 1 := by omega
    rw [hg1, mul_one, sub_self, zero_mul]

/-- Submultiplicativity of the divisor count: `τ(h * g) ≤ τ(h) * τ(g)` for `h, g ≥ 1`. -/
private lemma card_divisors_mul_le {h g : ℕ} (hh : 0 < h) (hg : 0 < g) :
    (h * g).divisors.card ≤ h.divisors.card * g.divisors.card := by
  have hinj : Function.Injective
      (fun q : {d : ℕ // d ∈ (h * g).divisors} =>
        (Nat.gcd q.1 h, q.1 / Nat.gcd q.1 h)) := by
    intro q₁ q₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    apply Subtype.ext
    have hd₁ : Nat.gcd q₁.1 h ∣ q₁.1 := Nat.gcd_dvd_left q₁.1 h
    have hd₂ : Nat.gcd q₂.1 h ∣ q₂.1 := Nat.gcd_dvd_left q₂.1 h
    calc
      q₁.1 = Nat.gcd q₁.1 h * (q₁.1 / Nat.gcd q₁.1 h) := (Nat.mul_div_cancel' hd₁).symm
      _ = Nat.gcd q₂.1 h * (q₂.1 / Nat.gcd q₂.1 h) := congrArg₂ (· * ·) h1 h2
      _ = q₂.1 := Nat.mul_div_cancel' hd₂
  have himg : Finset.image
      (fun q : ℕ => (Nat.gcd q h, q / Nat.gcd q h)) (h * g).divisors ⊆
        h.divisors ×ˢ g.divisors := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hq_dvd : q ∣ h * g := Nat.dvd_of_mem_divisors hq
    have hd_pos : 0 < Nat.gcd q h := Nat.gcd_pos_of_pos_right q hh
    have hd_mem : Nat.gcd q h ∈ h.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q h, hh.ne'⟩
    have hq_eq : Nat.gcd q h * (q / Nat.gcd q h) = q :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q h)
    have hh_eq : Nat.gcd q h * (h / Nat.gcd q h) = h :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right q h)
    have hcop_quot : Nat.Coprime (q / Nat.gcd q h) (h / Nat.gcd q h) :=
      Nat.coprime_div_gcd_div_gcd hd_pos
    have hquot_dvd_mul : (q / Nat.gcd q h) ∣ (h / Nat.gcd q h) * g := by
      rcases hq_dvd with ⟨k, hk⟩
      have hmul : Nat.gcd q h * ((q / Nat.gcd q h) * k) =
          Nat.gcd q h * ((h / Nat.gcd q h) * g) := by
        calc
          Nat.gcd q h * ((q / Nat.gcd q h) * k)
            = (Nat.gcd q h * (q / Nat.gcd q h)) * k := by ring
          _ = q * k := by rw [hq_eq]
          _ = h * g := hk.symm
          _ = (Nat.gcd q h * (h / Nat.gcd q h)) * g := by rw [hh_eq]
          _ = Nat.gcd q h * ((h / Nat.gcd q h) * g) := by ring
      exact ⟨k, (Nat.mul_right_inj hd_pos.ne').mp hmul.symm⟩
    have hquot_dvd_g : (q / Nat.gcd q h) ∣ g :=
      hcop_quot.dvd_of_dvd_mul_left hquot_dvd_mul
    exact Finset.mem_product.mpr ⟨hd_mem, Nat.mem_divisors.mpr ⟨hquot_dvd_g, hg.ne'⟩⟩
  have hcard_eq : (Finset.image (fun q : ℕ => (Nat.gcd q h, q / Nat.gcd q h))
      (h * g).divisors).card = (h * g).divisors.card := by
    refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq => ?_
    exact congrArg Subtype.val (hinj (a₁ := ⟨q₁, hq₁⟩) (a₂ := ⟨q₂, hq₂⟩) heq)
  calc
    (h * g).divisors.card
      = (Finset.image (fun q : ℕ => (Nat.gcd q h, q / Nat.gcd q h)) (h * g).divisors).card :=
        hcard_eq.symm
    _ ≤ (h.divisors ×ˢ g.divisors).card := Finset.card_le_card himg
    _ = h.divisors.card * g.divisors.card := Finset.card_product _ _

/-- **Unweighted GCD-Gram Entry Bound:** for `w ≡ 1`, `h ≥ 1`, and `a, b ≥ 1`,
`0 ≤ D_1(Q, h gcd(a, b)) - D_1(Q, h) ≤ τ(h) τ(gcd(a, b))`. -/
theorem unweighted_gram_diff_le_tau_mul_tau {h Q a b : ℕ} (hh : 1 ≤ h) (ha : 1 ≤ a) :
    0 ≤ weightedDivisorTrunc (fun _ => 1) Q (h * Nat.gcd a b) -
        weightedDivisorTrunc (fun _ => 1) Q h ∧
      weightedDivisorTrunc (fun _ => 1) Q (h * Nat.gcd a b) -
        weightedDivisorTrunc (fun _ => 1) Q h ≤
        (h.divisors.card : ℝ) * ((Nat.gcd a b).divisors.card : ℝ) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hsub1 : (Finset.Icc 1 Q).filter (fun q => q ∣ h) ⊆
      (Finset.Icc 1 Q).filter (fun q => q ∣ h * Nat.gcd a b) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqh⟩
    exact Finset.mem_filter.mpr ⟨hqI, dvd_mul_of_dvd_left hqh _⟩
  have hsub2 : (Finset.Icc 1 Q).filter (fun q => q ∣ h * Nat.gcd a b) ⊆
      (h * Nat.gcd a b).divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, (Nat.mul_pos hh hg).ne'⟩
  unfold weightedDivisorTrunc
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hle1 : (((Finset.Icc 1 Q).filter (fun q => q ∣ h)).card : ℝ) ≤
      (((Finset.Icc 1 Q).filter (fun q => q ∣ h * Nat.gcd a b)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub1
  have hle2 : (((Finset.Icc 1 Q).filter (fun q => q ∣ h * Nat.gcd a b)).card : ℝ) ≤
      (h.divisors.card : ℝ) * ((Nat.gcd a b).divisors.card : ℝ) := by
    have hnat := (Finset.card_le_card hsub2).trans (card_divisors_mul_le hh hg)
    exact_mod_cast hnat
  have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 Q).filter (fun q => q ∣ h)).card : ℝ) :=
    Nat.cast_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- **Linear Modulus-Weight GCD-Gram Inflation:** under `w(q) = q` at `h = 1` and prime `p ≤ Q`,
`D_id(Q, p) - D_id(Q, 1) = p`. -/
theorem linearWeight_gram_diff_prime {p Q : ℕ} (hp : p.Prime) (hpQ : p ≤ Q) :
    weightedDivisorTrunc (fun q => (q : ℝ)) Q p -
      weightedDivisorTrunc (fun q => (q : ℝ)) Q 1 = (p : ℝ) := by
  unfold weightedDivisorTrunc
  have h1Q : 1 ≤ Q := hp.one_le.trans hpQ
  have hfilt_p : (Finset.Icc 1 Q).filter (fun q => q ∣ p) = ({1, p} : Finset ℕ) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hqp⟩ => hp.eq_one_or_self_of_dvd q hqp, ?_⟩
    intro hq_eq
    rcases hq_eq with rfl | rfl
    · exact ⟨⟨le_rfl, h1Q⟩, one_dvd p⟩
    · exact ⟨⟨hp.one_le, hpQ⟩, dvd_refl q⟩
  have hfilt_1 : (Finset.Icc 1 Q).filter (fun q => q ∣ 1) = ({1} : Finset ℕ) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Nat.dvd_one]
    refine ⟨fun ⟨_, hq1⟩ => hq1, ?_⟩
    rintro rfl
    exact ⟨⟨le_rfl, h1Q⟩, rfl⟩
  rw [hfilt_p, hfilt_1, Finset.sum_pair hp.one_lt.ne, Finset.sum_singleton]
  ring

/-! ## §4. Reduced-Modulus GCD-Stratified Outer-Support Transfer and Terminal Counterexample -/

/-- General two-variable shared-label inner sum `S_q(h) = ∑_{a ∈ A, q ∣ a h} c(a, h)`. -/
def sharedLabelInnerSum (A : Finset ℕ) (c : ℕ → ℕ → ℂ) (q h : ℕ) : ℂ :=
  ∑ a ∈ A.filter (fun a => q ∣ a * h), c a h

/-- GCD-stratum partial label sum `S_{q, j}(h) = ∑_{a ∈ A, gcd(q, a) = j} c(a, h)`. -/
def sharedLabelStratumSum (A : Finset ℕ) (c : ℕ → ℕ → ℂ) (q j h : ℕ) : ℂ :=
  ∑ a ∈ A.filter (fun a => Nat.gcd q a = j), c a h

/-- Modulus-level shared-label root sum `T_mod(q) = ∑_{1 ≤ h ≤ H} u(h) S_q(h)`. -/
def sharedLabelRootSum (A : Finset ℕ) (u : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (H q : ℕ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 H, u h * sharedLabelInnerSum A c q h

/-- **Exact Reduced-Modulus GCD Stratification Identity:** for every `q ≥ 1` and `h : ℕ`,
`S_q(h) = ∑_{j ∈ q.divisors, (q / j) ∣ h} S_{q, j}(h)`. -/
theorem sharedLabelInnerSum_eq_gcd_strata
    (A : Finset ℕ) (c : ℕ → ℕ → ℂ) {q : ℕ} (hq : 1 ≤ q) (h : ℕ) :
    sharedLabelInnerSum A c q h =
      ∑ j ∈ q.divisors.filter (fun j => (q / j) ∣ h),
        sharedLabelStratumSum A c q j h := by
  unfold sharedLabelInnerSum sharedLabelStratumSum
  have hdvd_iff : ∀ a : ℕ, q ∣ a * h ↔ (q / Nat.gcd q a) ∣ h := by
    intro a
    let j := Nat.gcd q a
    have hj_pos : 0 < j := Nat.gcd_pos_of_pos_left a hq
    have hq_eq : j * (q / j) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q a)
    have ha_eq : j * (a / j) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right q a)
    have hcop : Nat.Coprime (q / j) (a / j) := Nat.coprime_div_gcd_div_gcd hj_pos
    constructor
    · rintro ⟨k, hk⟩
      have hmul : j * ((q / j) * k) = j * ((a / j) * h) := by
        calc
          j * ((q / j) * k) = (j * (q / j)) * k := by ring
          _ = q * k := by rw [hq_eq]
          _ = a * h := hk.symm
          _ = (j * (a / j)) * h := by rw [ha_eq]
          _ = j * ((a / j) * h) := by ring
      have hquot : (q / j) ∣ (a / j) * h := ⟨k, ((Nat.mul_right_inj hj_pos.ne').mp hmul).symm⟩
      exact hcop.dvd_of_dvd_mul_left hquot
    · rintro ⟨k, hk⟩
      refine ⟨(a / j) * k, ?_⟩
      calc
        a * h = (j * (a / j)) * ((q / j) * k) := by rw [ha_eq, ← hk]
        _ = (j * (q / j)) * ((a / j) * k) := by ring
        _ = q * ((a / j) * k) := by rw [hq_eq]
  calc
    (∑ a ∈ A.filter (fun a => q ∣ a * h), c a h)
      = ∑ a ∈ A, if (q / Nat.gcd q a) ∣ h then c a h else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext a; simp [hdvd_iff a]) fun _ _ => rfl
    _ = ∑ a ∈ A, ∑ j ∈ q.divisors,
          if (q / j) ∣ h ∧ Nat.gcd q a = j then c a h else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hmem : Nat.gcd q a ∈ q.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q a, (by omega : q ≠ 0)⟩
          rw [Finset.sum_eq_single (Nat.gcd q a)]
          · simp
          · intro j _ hj_ne; simp [hj_ne.symm]
          · intro hnot; exact absurd hmem hnot
    _ = ∑ j ∈ q.divisors, ∑ a ∈ A,
          if (q / j) ∣ h ∧ Nat.gcd q a = j then c a h else 0 :=
          Finset.sum_comm
    _ = ∑ j ∈ q.divisors.filter (fun j => (q / j) ∣ h),
          ∑ a ∈ A.filter (fun a => Nat.gcd q a = j), c a h := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjh : (q / j) ∣ h
          · simp [hjh, Finset.sum_filter]
          · simp [hjh]

/-- **Exact Reduced-Modulus GCD-Stratified Outer-Support Cauchy Transfer:**
`(∑_{1 ≤ q ≤ Q} ‖T_mod(q)‖)^2 ≤ (H ∑_{1 ≤ q ≤ Q} τ(q) / q) *
  (∑_{1 ≤ q ≤ Q} ∑_{j ∈ q.divisors} j ∑_{1 ≤ h ≤ H, (q / j) ∣ h} ‖S_{q, j}(h)‖^2)`. -/
theorem sq_sum_sharedLabelRoot_le_gcd_stratified
    (A : Finset ℕ) {u : ℕ → ℂ} (c : ℕ → ℕ → ℂ) {H Q : ℕ}
    (hu : ∀ h ∈ Finset.Icc 1 H, ‖u h‖ ≤ 1) :
    (∑ q ∈ Finset.Icc 1 Q, ‖sharedLabelRootSum A u c H q‖) ^ 2 ≤
      ((H : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) / (q : ℝ)) *
        (∑ q ∈ Finset.Icc 1 Q,
          ∑ j ∈ q.divisors,
            (j : ℝ) * ∑ h ∈ (Finset.Icc 1 H).filter (fun h => (q / j) ∣ h),
              ‖sharedLabelStratumSum A c q j h‖ ^ 2) := by
  let Pset : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 Q).biUnion (fun q => q.divisors.image (fun j => (q, j)))
  let EJ : ℕ × ℕ → ℝ := fun p =>
    ∑ h ∈ (Finset.Icc 1 H).filter (fun h => (p.1 / p.2) ∣ h),
      ‖sharedLabelStratumSum A c p.1 p.2 h‖ ^ 2
  have hsum_le :
      (∑ q ∈ Finset.Icc 1 Q, ‖sharedLabelRootSum A u c H q‖) ≤
        ∑ p ∈ Pset,
          Real.sqrt ((H : ℝ) / (p.1 : ℝ)) * Real.sqrt ((p.2 : ℝ) * EJ p) := by
    have hbi :
        (∑ p ∈ Pset, Real.sqrt ((H : ℝ) / (p.1 : ℝ)) * Real.sqrt ((p.2 : ℝ) * EJ p)) =
          ∑ q ∈ Finset.Icc 1 Q,
            ∑ j ∈ q.divisors,
              Real.sqrt ((H : ℝ) / (q : ℝ)) * Real.sqrt ((j : ℝ) * EJ (q, j)) := by
      dsimp only [Pset]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_image]
        intro j₁ _ j₂ _ heq
        exact congrArg Prod.snd heq
      · intro q₁ _ q₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [hbi]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hroot_strata :
        ‖sharedLabelRootSum A u c H q‖ ≤
          ∑ j ∈ q.divisors,
            ∑ h ∈ (Finset.Icc 1 H).filter (fun h => (q / j) ∣ h),
              ‖sharedLabelStratumSum A c q j h‖ := by
      unfold sharedLabelRootSum
      have h1 : ‖∑ h ∈ Finset.Icc 1 H, u h * sharedLabelInnerSum A c q h‖ ≤
          ∑ h ∈ Finset.Icc 1 H, ‖sharedLabelInnerSum A c q h‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
        rw [norm_mul]
        calc
          ‖u h‖ * ‖sharedLabelInnerSum A c q h‖ ≤ 1 * ‖sharedLabelInnerSum A c q h‖ :=
            mul_le_mul_of_nonneg_right (hu h hh) (norm_nonneg _)
          _ = _ := one_mul _
      refine h1.trans ?_
      have h2 : (∑ h ∈ Finset.Icc 1 H, ‖sharedLabelInnerSum A c q h‖) ≤
          ∑ h ∈ Finset.Icc 1 H,
            ∑ j ∈ q.divisors.filter (fun j => (q / j) ∣ h),
              ‖sharedLabelStratumSum A c q j h‖ := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [sharedLabelInnerSum_eq_gcd_strata A c hq1 h]
        exact norm_sum_le _ _
      refine h2.trans (le_of_eq ?_)
      calc
        (∑ h ∈ Finset.Icc 1 H,
            ∑ j ∈ q.divisors.filter (fun j => (q / j) ∣ h),
              ‖sharedLabelStratumSum A c q j h‖)
          = ∑ h ∈ Finset.Icc 1 H, ∑ j ∈ q.divisors,
              if (q / j) ∣ h then ‖sharedLabelStratumSum A c q j h‖ else 0 :=
            Finset.sum_congr rfl fun h _ => Finset.sum_filter _ _
        _ = ∑ j ∈ q.divisors, ∑ h ∈ Finset.Icc 1 H,
              if (q / j) ∣ h then ‖sharedLabelStratumSum A c q j h‖ else 0 :=
            Finset.sum_comm
        _ = ∑ j ∈ q.divisors,
              ∑ h ∈ (Finset.Icc 1 H).filter (fun h => (q / j) ∣ h),
                ‖sharedLabelStratumSum A c q j h‖ :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    refine hroot_strata.trans (Finset.sum_le_sum fun j hj => ?_)
    have hj_dvd : j ∣ q := Nat.dvd_of_mem_divisors hj
    have hj_pos : 0 < j := Nat.pos_of_mem_divisors hj
    have hr_pos : 0 < q / j := Nat.div_pos (Nat.le_of_dvd hq1 hj_dvd) hj_pos
    have hqj_eq : (j : ℝ) * ((q / j : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hj_dvd
    have hcard_le :
        ((((Finset.Icc 1 H).filter (fun h => (q / j) ∣ h)).card : ℝ)) ≤
          ((H : ℝ) / (q : ℝ)) * (j : ℝ) := by
      refine (card_Icc_dvd_le_div H (q / j) hr_pos).trans (le_of_eq ?_)
      have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrR_ne : ((q / j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      apply (div_eq_iff hrR_ne).mpr
      calc
        (H : ℝ) = ((H : ℝ) / (q : ℝ)) * (q : ℝ) := (div_mul_cancel₀ (H : ℝ) hqR_ne).symm
        _ = ((H : ℝ) / (q : ℝ)) * (j : ℝ) * ((q / j : ℕ) : ℝ) := by rw [← hqj_eq]; ring
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (H : ℝ) / (q : ℝ))]
    apply Real.le_sqrt_of_sq_le
    refine (sq_sum_le_card_mul_sum_sq _ _).trans ?_
    have hmul := mul_le_mul_of_nonneg_right hcard_le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ EJ (q, j))
    dsimp only [EJ] at hmul ⊢
    linarith
  have hLHS_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, ‖sharedLabelRootSum A u c H q‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (pow_le_pow_left₀ hLHS_nn hsum_le 2).trans ?_
  refine (sq_sum_mul_le Pset
    (fun p => Real.sqrt ((H : ℝ) / (p.1 : ℝ)))
    (fun p => Real.sqrt ((p.2 : ℝ) * EJ p))).trans (le_of_eq ?_)
  have hbi_sum : ∀ F : ℕ × ℕ → ℝ,
      (∑ p ∈ Pset, F p) = ∑ q ∈ Finset.Icc 1 Q, ∑ j ∈ q.divisors, F (q, j) := by
    intro F
    dsimp only [Pset]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image]
      intro j₁ _ j₂ _ heq
      exact congrArg Prod.snd heq
    · intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  rw [hbi_sum, hbi_sum]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hsq : ∀ j ∈ q.divisors, (Real.sqrt ((H : ℝ) / (q : ℝ))) ^ 2 = (H : ℝ) / (q : ℝ) :=
      fun _ _ => Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
    have hEJ_nn : 0 ≤ EJ (q, j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg j) hEJ_nn)

/-- **Terminal Whole-Label Counterexample Falsifying Naive `H / q` Outer-Support Transfer:**
for every `M ≥ 2`, there exist `H = 1`, `A = Qset = [M + 1, 2 M]` (cardinality `M`), and unit
coefficients `u ≡ 1`, `c ≡ 1` such that
`(∑_{q ∈ Qset} ‖T_mod(q)‖)^2 = M^2 > M > (H ∑_{q ∈ Qset} 1 / q) (∑_{1 ≤ h ≤ H} ∑_{q ∈ Qset} ‖S_q(h)‖^2)`. -/
theorem exists_terminal_labels_violating_naive_outer_support {M : ℕ} (hM : 2 ≤ M) :
    let H : ℕ := 1
    let A : Finset ℕ := Finset.Icc (M + 1) (2 * M)
    let Qset : Finset ℕ := Finset.Icc (M + 1) (2 * M)
    let u : ℕ → ℂ := fun _ => 1
    let c : ℕ → ℕ → ℂ := fun _ _ => 1
    ((H : ℝ) * ∑ q ∈ Qset, 1 / (q : ℝ)) *
        (∑ h ∈ Finset.Icc 1 H, ∑ q ∈ Qset, ‖sharedLabelInnerSum A c q h‖ ^ 2) < (M : ℝ) ∧
      (M : ℝ) < (M : ℝ) ^ 2 ∧
      (∑ q ∈ Qset, ‖sharedLabelRootSum A u c H q‖) ^ 2 = (M : ℝ) ^ 2 := by
  dsimp only
  let A : Finset ℕ := Finset.Icc (M + 1) (2 * M)
  have hcard_A : A.card = M := by
    dsimp only [A]
    rw [Nat.card_Icc]
    omega
  have hS_one : ∀ q ∈ A, sharedLabelInnerSum A (fun _ _ => 1) q 1 = 1 := by
    intro q hq
    unfold sharedLabelInnerSum
    have hfilt : A.filter (fun a => q ∣ a * 1) = ({q} : Finset ℕ) := by
      ext a
      simp only [Finset.mem_filter, mul_one, Finset.mem_singleton]
      refine ⟨fun ⟨ha, hqa⟩ => ?_, ?_⟩
      · rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
        rcases Finset.mem_Icc.mp hq with ⟨hq1, _⟩
        rcases hqa with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hz : k = 0 := by omega
          rw [hz, mul_zero] at ha1; omega
        have hk_lt2 : k < 2 := by
          by_contra hk2
          have h2k : 2 ≤ k := by omega
          have hmul2 : (M + 1) * 2 ≤ q * k := Nat.mul_le_mul hq1 h2k
          omega
        have hk_eq : k = 1 := by omega
        rw [hk_eq, mul_one]
      · intro haq
        rw [haq]
        exact ⟨hq, dvd_refl q⟩
    rw [hfilt, Finset.sum_singleton]
  have hT_one : ∀ q ∈ A, sharedLabelRootSum A (fun _ => 1) (fun _ _ => 1) 1 q = 1 := by
    intro q hq
    unfold sharedLabelRootSum
    rw [Finset.Icc_self, Finset.sum_singleton, one_mul, hS_one q hq]
  have hLHS : (∑ q ∈ A, ‖sharedLabelRootSum A (fun _ => 1) (fun _ _ => 1) 1 q‖) ^ 2 =
      (M : ℝ) ^ 2 := by
    have hcongr : (∑ q ∈ A, ‖sharedLabelRootSum A (fun _ => 1) (fun _ _ => 1) 1 q‖) =
        ∑ _q ∈ A, (1 : ℝ) :=
      Finset.sum_congr rfl fun q hq => by rw [hT_one q hq, norm_one]
    rw [hcongr, Finset.sum_const, hcard_A, nsmul_eq_mul, mul_one]
  have hE : (∑ h ∈ Finset.Icc 1 1, ∑ q ∈ A,
      ‖sharedLabelInnerSum A (fun _ _ => 1) q h‖ ^ 2) = (M : ℝ) := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hcongr : (∑ q ∈ A, ‖sharedLabelInnerSum A (fun _ _ => 1) q 1‖ ^ 2) =
        ∑ _q ∈ A, (1 : ℝ) :=
      Finset.sum_congr rfl fun q hq => by rw [hS_one q hq, norm_one, one_pow]
    rw [hcongr, Finset.sum_const, hcard_A, nsmul_eq_mul, mul_one]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hharm_lt : (∑ q ∈ A, 1 / (q : ℝ)) < 1 := by
    have hne : A.Nonempty := by
      rw [← Finset.card_pos, hcard_A]
      omega
    have hlt_each : ∀ q ∈ A, 1 / (q : ℝ) < 1 / (M : ℝ) := by
      intro q hq
      have hMq : (M : ℝ) < (q : ℝ) := by
        have h1 : M + 1 ≤ q := (Finset.mem_Icc.mp hq).1
        exact_mod_cast (show M < q by omega)
      exact one_div_lt_one_div_of_lt hM_pos hMq
    calc
      (∑ q ∈ A, 1 / (q : ℝ))
        < ∑ _q ∈ A, 1 / (M : ℝ) := Finset.sum_lt_sum_of_nonempty hne hlt_each
      _ = 1 := by
          rw [Finset.sum_const, hcard_A, nsmul_eq_mul, mul_one_div, div_self hM_pos.ne']
  refine ⟨?_, ?_, hLHS⟩
  · rw [hE, Nat.cast_one, one_mul]
    calc
      (∑ q ∈ A, 1 / (q : ℝ)) * (M : ℝ) < 1 * (M : ℝ) :=
        mul_lt_mul_of_pos_right hharm_lt hM_pos
      _ = (M : ℝ) := one_mul _
  · nlinarith

/-! ## §5. Orthogonal Matched-Block Pinching Contraction -/

/-- Matrix pinched across matched row and column blocks `(R_g, C_g)_{g ∈ G}`. -/
def matchedBlockPinching {I J G : Type*}
    (Gset : Finset G) (R : G → Finset I) (C : G → Finset J) (K : I → J → ℂ)
    (i : I) (j : J) : ℂ :=
  ∑ g ∈ Gset, if i ∈ R g ∧ j ∈ C g then K i j else 0

/-- **Orthogonal Matched-Block Pinching Contraction:** if `R` is pairwise disjoint on `Gset`, `C`
is pairwise disjoint on `Gset`, and `K` has `ℓ^2 → ℓ^2` operator norm at most `B`, then the matched
block pinching `matchedBlockPinching Gset R C K` also has `ℓ^2 → ℓ^2` operator norm at most `B`. -/
theorem norm_sq_matchedBlockPinching_le {I J G : Type*}
    (Iset : Finset I) (Jset : Finset J) (Gset : Finset G)
    (R : G → Finset I) (C : G → Finset J)
    (hR_sub : ∀ g ∈ Gset, R g ⊆ Iset) (hC_sub : ∀ g ∈ Gset, C g ⊆ Jset)
    (hR_disj : (Gset : Set G).PairwiseDisjoint R)
    (hC_disj : (Gset : Set G).PairwiseDisjoint C)
    (K : I → J → ℂ) {B : ℝ}
    (hK : ∀ v : J → ℂ,
      (∑ i ∈ Iset, ‖∑ j ∈ Jset, K i j * v j‖ ^ 2) ≤ B ^ 2 * ∑ j ∈ Jset, ‖v j‖ ^ 2)
    (v : J → ℂ) :
    (∑ i ∈ Iset, ‖∑ j ∈ Jset, matchedBlockPinching Gset R C K i j * v j‖ ^ 2) ≤
      B ^ 2 * ∑ j ∈ Jset, ‖v j‖ ^ 2 := by
  have hbi_R_sub : Gset.biUnion R ⊆ Iset :=
    Finset.biUnion_subset.mpr hR_sub
  have hout_zero : ∀ i ∈ Iset, i ∉ Gset.biUnion R →
      ‖∑ j ∈ Jset, matchedBlockPinching Gset R C K i j * v j‖ ^ 2 = 0 := by
    intro i _ hi_not
    have hinner0 : (∑ j ∈ Jset, matchedBlockPinching Gset R C K i j * v j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpinch0 : matchedBlockPinching Gset R C K i j = 0 := by
        unfold matchedBlockPinching
        refine Finset.sum_eq_zero fun g hg => ?_
        rw [if_neg]
        rintro ⟨hiR, _⟩
        exact hi_not (Finset.mem_biUnion.mpr ⟨g, hg, hiR⟩)
      rw [hpinch0, zero_mul]
    rw [hinner0, norm_zero, sq, mul_zero]
  rw [← Finset.sum_subset hbi_R_sub hout_zero, Finset.sum_biUnion hR_disj]
  have hblock : ∀ g ∈ Gset,
      (∑ i ∈ R g, ‖∑ j ∈ Jset, matchedBlockPinching Gset R C K i j * v j‖ ^ 2) ≤
        B ^ 2 * ∑ j ∈ C g, ‖v j‖ ^ 2 := by
    intro g hg
    let vg : J → ℂ := fun j => if j ∈ C g then v j else 0
    have hrow_eq : ∀ i ∈ R g,
        (∑ j ∈ Jset, matchedBlockPinching Gset R C K i j * v j) =
          ∑ j ∈ Jset, K i j * vg j := by
      intro i hiR
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [vg]
      unfold matchedBlockPinching
      rw [Finset.sum_eq_single g]
      · by_cases hjC : j ∈ C g
        · simp [hiR, hjC]
        · simp [hiR, hjC]
      · intro g' hg' hne
        have hdisj := hR_disj hg hg' hne.symm
        have hnot_i : i ∉ R g' := Finset.disjoint_left.mp hdisj hiR
        simp [hnot_i]
      · intro hnot; exact absurd hg hnot
    have hsum_R :
        (∑ i ∈ R g, ‖∑ j ∈ Jset, matchedBlockPinching Gset R C K i j * v j‖ ^ 2) =
          ∑ i ∈ R g, ‖∑ j ∈ Jset, K i j * vg j‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hrow_eq i hi]
    rw [hsum_R]
    have hle_I :
        (∑ i ∈ R g, ‖∑ j ∈ Jset, K i j * vg j‖ ^ 2) ≤
          ∑ i ∈ Iset, ‖∑ j ∈ Jset, K i j * vg j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (hR_sub g hg) fun _ _ _ => sq_nonneg _
    have hvg_norm' : (∑ j ∈ Jset, ‖vg j‖ ^ 2) = ∑ j ∈ C g, ‖v j‖ ^ 2 := by
      have h1 : (∑ j ∈ Jset, ‖vg j‖ ^ 2) = ∑ j ∈ Jset.filter (fun j => j ∈ C g), ‖v j‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [vg]
        by_cases hj : j ∈ C g
        · simp [hj]
        · simp [hj]
      have hfilt_eq : Jset.filter (fun j => j ∈ C g) = C g := by
        ext j
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨_, hj⟩ => hj, fun hj => ⟨hC_sub g hg hj, hj⟩⟩
      rw [h1, hfilt_eq]
    exact hle_I.trans ((hK vg).trans (by rw [hvg_norm']))
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_biUnion hC_disj]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hC_sub)
      fun _ _ _ => sq_nonneg _)
    (sq_nonneg B)

#print axioms pow_four_sum_max_commonCofactor_le
#print axioms sum_max_commonCofactor_le
#print axioms simultaneousRootEnergy_eq_gcd_gram
#print axioms simultaneousRootEnergy_eq_main_add_remainder
#print axioms sharedLabelRemainder_nonneg
#print axioms sharedLabelRemainder_eq_offCoprime_gram
#print axioms unweighted_gram_diff_le_tau_mul_tau
#print axioms linearWeight_gram_diff_prime
#print axioms sharedLabelInnerSum_eq_gcd_strata
#print axioms sq_sum_sharedLabelRoot_le_gcd_stratified
#print axioms exists_terminal_labels_violating_naive_outer_support
#print axioms norm_sq_matchedBlockPinching_le

end
end GaloisForLFunctions.Goldbach.Parity
