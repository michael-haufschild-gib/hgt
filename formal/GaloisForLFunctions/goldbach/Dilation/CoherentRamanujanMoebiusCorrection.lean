import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic
import GaloisForLFunctions.goldbach.Parity.PowerSavingMoebiusProgressions

/-!
# Unconditional Power-Saving Möbius Payment of the Prime-Dilation Coherent Ramanujan Correction

In the Möbius prime-dilation amplifier identity
`∑_{1 ≤ r < T} μ(r) d_X(T - r) ω_𝒫(r) = - ∑_{p ∈ 𝒫} ∑_{1 ≤ s ≤ (T - 1) / p, ¬(p ∣ s)} μ(s) d_X(T - p s)`,
decomposing `d_X(v) = ρ_X(v) R_Q(v) + a_{X, Q}(v)` isolates the coherent Ramanujan correction
`C_{T, X, Q}(p) = ∑_{1 ≤ s ≤ (T - 1) / p, ¬(p ∣ s)} μ(s) ρ_X(T - p s) R_Q(T - p s)`.

This module establishes the exact algebraic reductions and unconditional Stage-2 power-saving
estimate closing the coherent Ramanujan correction obligation:

1. **Meissel reciprocal bound and Ramanujan divisor-Mertens expansion**
   (`abs_sum_moebius_div_le_one`, `ramanujanTruncation_eq_sum_dvd_moebiusRecip`):
   `|∑_{1 ≤ k ≤ M} μ(k) / k| ≤ 1` for every `M ≥ 1`, and for every `v ≥ 1`,
   `R_Q(v) = ∑_{1 ≤ e ≤ Q, e ∣ v} ∑_{1 ≤ k ≤ Q / e} μ(k) / k`.

2. **Exact `p`-power mask-inversion tower and `gcd(e, T)`-factored progression reduction**
   (`two_term_mask_truncation_false_witness`, `sum_moebius_coprime_prime_eq_tower`,
   `sum_moebius_dilated_dvd_eq`):
   - two-term mask truncation fails at `p = 2, Y = 4` (`0 ≠ -1`), whereas full `p`-power telescoping
     `∑_{k = 0}^K G(Y / p^k, p_inv^k a)` is exact at fixed modulus `e` whenever `Y < p^(K + 1)`;
   - for prime `p ∤ T` and `p S ≤ T`, `∑_{1 ≤ s ≤ S, ¬(p ∣ s), e ∣ (T - p s)} μ(s)` vanishes when
     `p ∣ e`, and when `¬(p ∣ e)` equals
     `μ(g) ∑_{1 ≤ u ≤ S / g, gcd(u, p g) = 1, u ≡ p_inv T' [MOD e']} μ(u)`
     where `g = gcd(e, T)`, `e' = e / g`, `T' = T / g`, and `gcd(p_inv T', e') = 1`.

3. **Unimodal total-variation bound and unconditional Stage-2 power-saving payment**
   (`dilatedProductDensity_totalVariation_le`, `exists_abs_coherentRamanujanCorrection_le`,
   `exists_sum_pool_abs_coherentRamanujanCorrection_le_pow`):
   `s ↦ ρ_X(T - p s)` has discrete total variation plus endpoint magnitude `≤ 3 log 2` (in fact
   `≤ 2 log 2`), yielding `|C_{T, X, Q}(p)| ≤ C Q^(1 + ε) p^(2 ε) ((T / p) + 1)^(139987 / 160000 + ε)`
   and `∑_{p ∈ 𝒫} |C_{T, X, Q}(p)| ≤ C_0 (X + 1)^(15 / 8)` unconditionally.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section
set_option autoImplicit false

/-! ## §1. Definitions, Meissel Reciprocal Bound, and Ramanujan Divisor-Mertens Identity -/

/-- Divisor-sum Ramanujan value `c_d(v) = ∑_{e ∣ gcd(d, v)} e μ(d / e)`. -/
def divisorRamanujanSum (d v : ℕ) : ℝ :=
  ∑ e ∈ (Nat.gcd d v).divisors, (e : ℝ) * (μ (d / e) : ℝ)

/-- Truncated Ramanujan singular-series factor `R_Q(v) = ∑_{1 ≤ d ≤ Q} c_d(v) / d`. -/
def ramanujanTruncation (Q v : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 Q, divisorRamanujanSum d v / (d : ℝ)

/-- Continuous triangular balanced-product archimedean density `ρ_X(v)` evaluated at `v : ℕ`. -/
def balancedArchimedeanDensity (X v : ℕ) : ℝ :=
  if 1 ≤ X ∧ X ^ 2 ≤ v ∧ v ≤ 2 * X ^ 2 then
    Real.log ((v : ℝ) / (X : ℝ) ^ 2)
  else if 1 ≤ X ∧ 2 * X ^ 2 < v ∧ v ≤ 4 * X ^ 2 then
    Real.log (4 * (X : ℝ) ^ 2 / (v : ℝ))
  else
    0

/-- Coherent prime-dilation Ramanujan correction at prime `p`:
`C_{T, X, Q}(p) = ∑_{1 ≤ s ≤ (T - 1) / p, ¬(p ∣ s)} μ(s) ρ_X(T - p s) R_Q(T - p s)`. -/
def coherentRamanujanCorrection (T X Q p : ℕ) : ℝ :=
  ∑ s ∈ (Finset.Icc 1 ((T - 1) / p)).filter (fun s => ¬ p ∣ s),
    (μ s : ℝ) * balancedArchimedeanDensity X (T - p * s) * ramanujanTruncation Q (T - p * s)

private lemma abs_moebius_le_one_corr (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma card_Icc_multiples (M k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Icc 1 M).filter (fun n => k ∣ n)).card = M / k := by
  have hbij : ((Finset.Icc 1 M).filter (fun n => k ∣ n)).card =
      (Finset.Icc 1 (M / k)).card := by
    refine Finset.card_bij (fun n _ => n / k) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hkn⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnM⟩
      have hmul : k * (n / k) = n := Nat.mul_div_cancel' hkn
      have hq1 : 1 ≤ n / k := by
        by_contra h0
        have hz : n / k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, mul_zero] at hmul; omega
      exact Finset.mem_Icc.mpr ⟨hq1, Nat.div_le_div_right hnM⟩
    · intro n₁ h₁ n₂ h₂ heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, heq]
    · intro q hq
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqM⟩
      refine ⟨k * q, ?_, Nat.mul_div_cancel_left q hk⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk hq1, ?_⟩, dvd_mul_right k q⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp hqM
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

/-- Meissel's exact floor identity `∑_{1 ≤ k ≤ M} μ(k) ⌊M / k⌋ = 1` for `M ≥ 1`. -/
private lemma sum_moebius_mul_natDiv_eq_one {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) * ((M / k : ℕ) : ℝ)) = 1 := by
  have hZ : (∑ k ∈ Finset.Icc 1 M, (μ k : ℤ) * ((M / k : ℕ) : ℤ)) = 1 := by
    have hinner : ∀ n ∈ Finset.Icc 1 M,
        (∑ k ∈ Finset.Icc 1 M, if k ∣ n then (μ k : ℤ) else 0) = if n = 1 then 1 else 0 := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
      have hconv : ((μ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)) n =
          (1 : ArithmeticFunction ℤ) n := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hconv
      rw [← hconv, ← Finset.sum_filter]
      have hfeq : (Finset.Icc 1 M).filter (fun k => k ∣ n) = n.divisors := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hkn⟩ => ⟨hkn, by omega⟩,
          fun ⟨hkn, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hkn hn1, (Nat.le_of_dvd hn1 hkn).trans hnM⟩, hkn⟩⟩
      rw [hfeq]
    calc
      (∑ k ∈ Finset.Icc 1 M, (μ k : ℤ) * ((M / k : ℕ) : ℤ))
        = ∑ k ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if k ∣ n then (μ k : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [← Finset.sum_filter, Finset.sum_const,
              card_Icc_multiples M k (Finset.mem_Icc.mp hk).1]
            simp [mul_comm]
      _ = ∑ n ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, if k ∣ n then (μ k : ℤ) else 0 :=
            Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 M, if n = 1 then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl hinner
      _ = 1 := by
            rw [Finset.sum_ite_eq' (Finset.Icc 1 M) 1 (fun _ => (1 : ℤ)),
              if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)]
  exact_mod_cast hZ

/-- **Meissel's Universal Reciprocal Möbius Bound:** for every `M ≥ 1`,
`|∑_{1 ≤ k ≤ M} μ(k) / k| ≤ 1`. -/
theorem abs_sum_moebius_div_le_one {M : ℕ} (hM : 1 ≤ M) :
    |∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) / (k : ℝ)| ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmeissel := sum_moebius_mul_natDiv_eq_one hM
  have hdiff :
      (M : ℝ) * (∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) / (k : ℝ)) - 1 =
        ∑ k ∈ Finset.Icc 2 M, (μ k : ℝ) * ((M : ℝ) / (k : ℝ) - ((M / k : ℕ) : ℝ)) := by
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
    rw [Finset.mul_sum, ← hmeissel, ← Finset.sum_sub_distrib, hsplit, Finset.sum_insert h1_not]
    have h1_zero :
        (M : ℝ) * ((μ 1 : ℝ) / ((1 : ℕ) : ℝ)) - (μ 1 : ℝ) * ((M / 1 : ℕ) : ℝ) = 0 := by
      simp
    rw [h1_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => by ring
  have htail_le :
      |∑ k ∈ Finset.Icc 2 M, (μ k : ℝ) * ((M : ℝ) / (k : ℝ) - ((M / k : ℕ) : ℝ))| ≤
        (M : ℝ) - 1 := by
    calc
      |∑ k ∈ Finset.Icc 2 M, (μ k : ℝ) * ((M : ℝ) / (k : ℝ) - ((M / k : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 2 M, |(μ k : ℝ) * ((M : ℝ) / (k : ℝ) - ((M / k : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 2 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := by linarith [(Finset.mem_Icc.mp hk).1]
          have hfrac := _root_.RHTower.natDiv_frac_mem (N := M) hk1
          rw [abs_mul, abs_of_nonneg hfrac.1]
          calc
            |(μ k : ℝ)| * ((M : ℝ) / (k : ℝ) - ((M / k : ℕ) : ℝ))
              ≤ 1 * 1 := mul_le_mul (abs_moebius_le_one_corr k) hfrac.2.le hfrac.1 zero_le_one
            _ = 1 := one_mul 1
      _ = ((Finset.Icc 2 M).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (M : ℝ) - 1 := by
          rw [Nat.card_Icc]
          have hsub : M + 1 - 2 = M - 1 := by omega
          rw [hsub, Nat.cast_sub hM]
          simp
  have hmul_abs : |(M : ℝ) * (∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) / (k : ℝ))| ≤ (M : ℝ) := by
    have htri := abs_add_le
      ((M : ℝ) * (∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) / (k : ℝ)) - 1) 1
    rw [sub_add_cancel, hdiff] at htri
    have h1 : |(1 : ℝ)| = 1 := abs_of_nonneg zero_le_one
    linarith
  rw [abs_mul, abs_of_pos hM_pos] at hmul_abs
  exact (le_div_iff₀' hM_pos).mp (by simpa [div_self hM_pos.ne'] using
    (div_le_div_of_nonneg_right hmul_abs hM_pos.le))

/-- **Exact Ramanujan Divisor-Mertens Identity:** for every `Q : ℕ` and `v ≥ 1`,
`R_Q(v) = ∑_{1 ≤ e ≤ Q, e ∣ v} ∑_{1 ≤ k ≤ Q / e} μ(k) / k`. -/
theorem ramanujanTruncation_eq_sum_dvd_moebiusRecip (Q : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    ramanujanTruncation Q v =
      ∑ e ∈ (Finset.Icc 1 Q).filter (fun e => e ∣ v),
        ∑ k ∈ Finset.Icc 1 (Q / e), (μ k : ℝ) / (k : ℝ) := by
  unfold ramanujanTruncation divisorRamanujanSum
  have hlhs :
      (∑ d ∈ Finset.Icc 1 Q,
          (∑ e ∈ (Nat.gcd d v).divisors, (e : ℝ) * (μ (d / e) : ℝ)) / (d : ℝ)) =
        ∑ de ∈ ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter
          (fun de : ℕ × ℕ => de.2 ∣ de.1 ∧ de.2 ∣ v),
          (de.2 : ℝ) * (μ (de.1 / de.2) : ℝ) / (de.1 : ℝ) := by
    simp_rw [Finset.sum_div]
    rw [← Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : (d : ℕ) × ℕ => (x.1, x.2))
      (fun y : ℕ × ℕ => ⟨y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hdI, he_div⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdQ⟩
      have hd_gcd : x.2 ∣ Nat.gcd x.1 v := (Nat.mem_divisors.mp he_div).1
      have hdv_d : x.2 ∣ x.1 := dvd_trans hd_gcd (Nat.gcd_dvd_left x.1 v)
      have hdv_v : x.2 ∣ v := dvd_trans hd_gcd (Nat.gcd_dvd_right x.1 v)
      have he1 : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hdv_d hd1
      have heQ : x.2 ≤ Q := (Nat.le_of_dvd hd1 hdv_d).trans hdQ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hdI, Finset.mem_Icc.mpr ⟨he1, heQ⟩⟩, hdv_d, hdv_v⟩
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyP, hdv_d, hdv_v⟩
      rcases Finset.mem_product.mp hyP with ⟨hdI, _⟩
      have hv0 : v ≠ 0 := by omega
      have hg0 : Nat.gcd y.1 v ≠ 0 := fun h0 => hv0 (Nat.eq_zero_of_gcd_eq_zero_right h0)
      exact Finset.mem_sigma.mpr ⟨hdI, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdv_d hdv_v, hg0⟩⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hlhs, ← Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun de : ℕ × ℕ => ⟨de.2, de.1 / de.2⟩)
    (fun ek : (e : ℕ) × ℕ => (ek.1 * ek.2, ek.1)) ?_ ?_ ?_ ?_ ?_
  · intro de hde
    rcases Finset.mem_filter.mp hde with ⟨hdeP, hdv_d, hdv_v⟩
    rcases Finset.mem_product.mp hdeP with ⟨hdI, heI⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdQ⟩
    have he1 : 1 ≤ de.2 := (Finset.mem_Icc.mp heI).1
    have hmul : de.2 * (de.1 / de.2) = de.1 := Nat.mul_div_cancel' hdv_d
    have hk1 : 1 ≤ de.1 / de.2 := by
      by_contra h0
      have hz : de.1 / de.2 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, mul_zero] at hmul; omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨heI, hdv_v⟩,
      Finset.mem_Icc.mpr ⟨hk1, Nat.div_le_div_right hdQ⟩⟩
  · intro ek hek
    rcases Finset.mem_sigma.mp hek with ⟨heF, hkI⟩
    rcases Finset.mem_filter.mp heF with ⟨heI, hdv_v⟩
    rcases Finset.mem_Icc.mp heI with ⟨he1, _⟩
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkQ⟩
    have hdQ : ek.1 * ek.2 ≤ Q := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le he1).mp hkQ
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos he1 hk1, hdQ⟩, heI⟩,
        dvd_mul_right ek.1 ek.2, hdv_v⟩
  · intro de hde
    dsimp only
    exact Prod.ext (Nat.mul_div_cancel' (Finset.mem_filter.mp hde).2.1) rfl
  · intro ek hek
    rcases Finset.mem_sigma.mp hek with ⟨heF, _⟩
    have he1 : 0 < ek.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp heF).1).1
    ext
    · rfl
    · exact Nat.mul_div_cancel_left ek.2 he1
  · intro de hde
    rcases Finset.mem_filter.mp hde with ⟨hdeP, hdv_d, _⟩
    rcases Finset.mem_product.mp hdeP with ⟨_, heI⟩
    have he_ne : (de.2 : ℝ) ≠ 0 := by
      have he1 : 1 ≤ de.2 := (Finset.mem_Icc.mp heI).1
      exact_mod_cast (show de.2 ≠ 0 by omega)
    have hmul : (de.1 : ℝ) = (de.2 : ℝ) * ((de.1 / de.2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdv_d).symm
    dsimp only
    rw [hmul, mul_div_mul_left _ _ he_ne]

/-! ## §2. Exact `p`-Power Mask-Inversion Tower and `gcd(e, T)`-Factored Progression Reduction -/

/-- **Two-Term Scale-`p` Mask-Truncation Falsification Witness (`p = 2, Y = 4`):**
`∑_{1 ≤ s ≤ 4, ¬(2 ∣ s)} μ(s) = 0`, whereas `∑_{1 ≤ s ≤ 4} μ(s) + ∑_{1 ≤ u ≤ 2} μ(u) = -1 ≠ 0`. -/
theorem two_term_mask_truncation_false_witness :
    (∑ s ∈ (Finset.Icc 1 4).filter (fun s => ¬ 2 ∣ s), (μ s : ℝ)) = 0 ∧
    (∑ s ∈ Finset.Icc 1 4, (μ s : ℝ)) + (∑ u ∈ Finset.Icc 1 2, (μ u : ℝ)) = -1 ∧
    (∑ s ∈ (Finset.Icc 1 4).filter (fun s => ¬ 2 ∣ s), (μ s : ℝ)) ≠
      (∑ s ∈ Finset.Icc 1 4, (μ s : ℝ)) + (∑ u ∈ Finset.Icc 1 2, (μ u : ℝ)) := by
  have hμ1 : (μ 1 : ℝ) = 1 := by simp
  have hμ2 : (μ 2 : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num
  have hμ3 : (μ 3 : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three]; norm_num
  have hμ4 : (μ 4 : ℝ) = 0 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by ring
    rw [h4, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have hI2 : Finset.Icc 1 2 = insert 1 {2} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hI4 : Finset.Icc 1 4 = insert 1 (insert 2 (insert 3 {4})) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hnd1 : ¬ (2 ∣ 1) := by omega
  have hd2 : 2 ∣ 2 := dvd_refl 2
  have hnd3 : ¬ (2 ∣ 3) := by omega
  have hd4 : 2 ∣ 4 := ⟨2, by ring⟩
  have hL : (∑ s ∈ (Finset.Icc 1 4).filter (fun s => ¬ 2 ∣ s), (μ s : ℝ)) = 0 := by
    rw [Finset.sum_filter, hI4,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton,
      if_pos hnd1, if_neg (not_not.mpr hd2), if_pos hnd3, if_neg (not_not.mpr hd4),
      hμ1, hμ3]
    ring
  have hR : (∑ s ∈ Finset.Icc 1 4, (μ s : ℝ)) + (∑ u ∈ Finset.Icc 1 2, (μ u : ℝ)) = -1 := by
    rw [hI4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton,
      hI2, Finset.sum_insert (by simp), Finset.sum_singleton,
      hμ1, hμ2, hμ3, hμ4]
    ring
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR]
  norm_num

/-- **Exact `p`-Power Telescoping Inversion of the Coprimality Mask at Fixed Modulus `e`:**
for prime `p`, `e ≥ 1` with `¬(p ∣ e)`, `p * p_inv ≡ 1 [MOD e]`, `a : ℕ`, and `Y < p^(K + 1)`,
`∑_{1 ≤ s ≤ Y, ¬(p ∣ s), s ≡ a [MOD e]} μ(s) = ∑_{k = 0}^K ∑_{1 ≤ u ≤ Y / p^k, u ≡ p_inv^k a [MOD e]} μ(u)`. -/
theorem sum_moebius_coprime_prime_eq_tower
    {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) (_hpe : ¬ p ∣ e)
    {p_inv : ℕ} (hinv : p * p_inv ≡ 1 [MOD e]) (a Y K : ℕ) (hYK : Y < p ^ (K + 1)) :
    (∑ s ∈ (Finset.Icc 1 Y).filter (fun s => ¬ p ∣ s ∧ s ≡ a [MOD e]), (μ s : ℝ)) =
      ∑ k ∈ Finset.range (K + 1),
        ∑ u ∈ (Finset.Icc 1 (Y / p ^ k)).filter (fun u => u ≡ p_inv ^ k * a [MOD e]),
          (μ u : ℝ) := by
  let F : ℕ → ℕ → ℝ := fun M b =>
    ∑ s ∈ (Finset.Icc 1 M).filter (fun s => ¬ p ∣ s ∧ s ≡ b [MOD e]), (μ s : ℝ)
  let G : ℕ → ℕ → ℝ := fun M b =>
    ∑ s ∈ (Finset.Icc 1 M).filter (fun s => s ≡ b [MOD e]), (μ s : ℝ)
  have hmod_iff : ∀ u b : ℕ, p * u ≡ b [MOD e] ↔ u ≡ p_inv * b [MOD e] := by
    intro u b
    constructor
    · intro hpu
      have h1 : (p * p_inv) * u ≡ p_inv * b [MOD e] := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hpu.mul_left p_inv
      have h2 : 1 * u ≡ (p * p_inv) * u [MOD e] := hinv.symm.mul_right u
      rw [one_mul] at h2
      exact h2.trans h1
    · intro hu
      have h1 : p * u ≡ (p * p_inv) * b [MOD e] := by
        simpa [mul_assoc] using hu.mul_left p
      have h2 : (p * p_inv) * b ≡ 1 * b [MOD e] := hinv.mul_right b
      rw [one_mul] at h2
      exact h1.trans h2
  have hstep : ∀ M b : ℕ, F M b = G M b + F (M / p) (p_inv * b) := by
    intro M b
    dsimp only [F, G]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 M).filter (fun s => s ≡ b [MOD e]))
      (fun s => p ∣ s) (fun s => (μ s : ℝ))
    have hnd_eq :
        ((Finset.Icc 1 M).filter (fun s => s ≡ b [MOD e])).filter (fun s => ¬ p ∣ s) =
          (Finset.Icc 1 M).filter (fun s => ¬ p ∣ s ∧ s ≡ b [MOD e]) := by
      ext s; simp only [Finset.mem_filter]; tauto
    have hd_sum :
        (∑ s ∈ ((Finset.Icc 1 M).filter (fun s => s ≡ b [MOD e])).filter (fun s => p ∣ s),
            (μ s : ℝ)) =
          - ∑ u ∈ (Finset.Icc 1 (M / p)).filter (fun u => ¬ p ∣ u ∧ u ≡ p_inv * b [MOD e]),
              (μ u : ℝ) := by
      have hbij :
          (∑ s ∈ ((Finset.Icc 1 M).filter (fun s => s ≡ b [MOD e])).filter (fun s => p ∣ s),
              (μ s : ℝ)) =
            ∑ u ∈ (Finset.Icc 1 (M / p)).filter (fun u => u ≡ p_inv * b [MOD e]),
              (μ (p * u) : ℝ) := by
        refine Finset.sum_nbij' (fun s => s / p) (fun u => p * u) ?_ ?_ ?_ ?_ ?_
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsF, hps⟩
          rcases Finset.mem_filter.mp hsF with ⟨hsI, hsmod⟩
          rcases Finset.mem_Icc.mp hsI with ⟨hs1, hsM⟩
          have hmul : p * (s / p) = s := Nat.mul_div_cancel' hps
          have hu1 : 1 ≤ s / p := by
            by_contra h0
            have hz : s / p = 0 := Nat.eq_zero_of_not_pos h0
            rw [hz, mul_zero] at hmul; omega
          have humod : s / p ≡ p_inv * b [MOD e] := (hmod_iff (s / p) b).mp (hmul ▸ hsmod)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hu1, Nat.div_le_div_right hsM⟩, humod⟩
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huI, humod⟩
          rcases Finset.mem_Icc.mp huI with ⟨hu1, huM⟩
          have hpu_M : p * u ≤ M := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hp.pos).mp huM
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hu1, hpu_M⟩, (hmod_iff u b).mpr humod⟩,
            dvd_mul_right p u⟩
        · intro s hs
          exact Nat.mul_div_cancel' (Finset.mem_filter.mp hs).2
        · intro u _
          exact Nat.mul_div_cancel_left u hp.pos
        · intro s hs
          rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hs).2]
      rw [hbij]
      have hsplit_u := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 (M / p)).filter (fun u => u ≡ p_inv * b [MOD e]))
        (fun u => p ∣ u) (fun u => (μ (p * u) : ℝ))).symm
      rw [hsplit_u]
      have hzero_p2 :
          (∑ u ∈ ((Finset.Icc 1 (M / p)).filter (fun u => u ≡ p_inv * b [MOD e])).filter
              (fun u => p ∣ u), (μ (p * u) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases (Finset.mem_filter.mp hu).2 with ⟨w, rfl⟩
        have hnsq : ¬ Squarefree (p * (p * w)) := fun hsq =>
          hp.not_isUnit (hsq p ⟨w, by ring⟩)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        simp
      rw [hzero_p2, zero_add]
      have hfeq_u :
          ((Finset.Icc 1 (M / p)).filter (fun u => u ≡ p_inv * b [MOD e])).filter
            (fun u => ¬ p ∣ u) =
          (Finset.Icc 1 (M / p)).filter (fun u => ¬ p ∣ u ∧ u ≡ p_inv * b [MOD e]) := by
        ext u; simp only [Finset.mem_filter]; tauto
      rw [hfeq_u, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hnp : ¬ p ∣ u := (Finset.mem_filter.mp hu).2.1
      have hcop : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hnp
      have hmult : μ (p * u) = μ p * μ u :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      rw [hmult, ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
    rw [hnd_eq, hd_sum] at hsplit
    linarith
  have htele : ∀ J : ℕ,
      F Y a = (∑ k ∈ Finset.range (J + 1), G (Y / p ^ k) (p_inv ^ k * a)) +
        F (Y / p ^ (J + 1)) (p_inv ^ (J + 1) * a) := by
    intro J
    induction J with
    | zero =>
        rw [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one, one_mul, pow_one, pow_one]
        exact hstep Y a
    | succ J ih =>
        rw [ih, hstep (Y / p ^ (J + 1)) (p_inv ^ (J + 1) * a),
          Nat.div_div_eq_div_mul, ← pow_succ, ← mul_assoc, ← pow_succ',
          Finset.sum_range_succ (fun k => G (Y / p ^ k) (p_inv ^ k * a)) (J + 1)]
        ring
  have hrem_zero : F (Y / p ^ (K + 1)) (p_inv ^ (K + 1) * a) = 0 := by
    have hdiv0 : Y / p ^ (K + 1) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hYK)
    dsimp only [F]
    rw [hdiv0]
    simp
  have hK := htele K
  rw [hrem_zero, add_zero] at hK
  exact hK

/-- **Exact Non-Coprime `gcd(e, T)`-Factored Möbius Progression Reduction:**
for prime `p` with `¬(p ∣ T)`, `e ≥ 1`, and `p * S ≤ T`:
- if `p ∣ e`, `∑_{1 ≤ s ≤ S, ¬(p ∣ s), e ∣ (T - p s)} μ(s) = 0`;
- if `¬(p ∣ e)`, with `g = gcd(e, T)`, `e' = e / g`, `T' = T / g`, and `p * p_inv ≡ 1 [MOD e']`,
  `Nat.Coprime (p_inv * T') e'` holds and
  `∑_{1 ≤ s ≤ S, ¬(p ∣ s), e ∣ (T - p s)} μ(s) = μ(g) ∑_{1 ≤ u ≤ S / g, gcd(u, p g) = 1, u ≡ p_inv T' [MOD e']} μ(u)`. -/
theorem sum_moebius_dilated_dvd_eq
    {p T e S : ℕ} (hp : p.Prime) (hpT : ¬ p ∣ T) (he : 1 ≤ e) (hS : p * S ≤ T) :
    (p ∣ e →
      (∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s ∧ e ∣ (T - p * s)), (μ s : ℝ)) = 0) ∧
    (¬ p ∣ e →
      let g := Nat.gcd e T
      let e' := e / g
      let T' := T / g
      ∀ {p_inv : ℕ}, p * p_inv ≡ 1 [MOD e'] →
        Nat.Coprime (p_inv * T') e' ∧
          (∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s ∧ e ∣ (T - p * s)), (μ s : ℝ)) =
            (μ g : ℝ) *
              ∑ u ∈ (Finset.Icc 1 (S / g)).filter
                  (fun u => Nat.Coprime u (p * g) ∧ u ≡ p_inv * T' [MOD e']),
                (μ u : ℝ)) := by
  constructor
  · intro hpe
    refine Finset.sum_eq_zero fun s hs => ?_
    rcases Finset.mem_filter.mp hs with ⟨hsI, _, he_dvd⟩
    have hs_le : s ≤ S := (Finset.mem_Icc.mp hsI).2
    have hps_le : p * s ≤ T := (Nat.mul_le_mul_left p hs_le).trans hS
    have hp_sub : p ∣ (T - p * s) := dvd_trans hpe he_dvd
    have hp_T : p ∣ T := by
      have hadd := dvd_add hp_sub (dvd_mul_right p s)
      rwa [Nat.sub_add_cancel hps_le] at hadd
    exact False.elim (hpT hp_T)
  · intro hpe
    dsimp only
    let g := Nat.gcd e T
    let e' := e / g
    let T' := T / g
    intro p_inv hinv
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left T he
    have hg_e : g * e' = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e T)
    have hg_T : g * T' = T := Nat.mul_div_cancel' (Nat.gcd_dvd_right e T)
    have he'_pos : 1 ≤ e' := by
      by_contra h0
      have hz : e' = 0 := by omega
      rw [hz, mul_zero] at hg_e; omega
    have hcop_eT : Nat.Coprime e' T' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hpg : ¬ p ∣ g := fun h => hpe (dvd_trans h (Nat.gcd_dvd_left e T))
    have hcop_pg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr hpg
    have hcop_pinv : Nat.Coprime p_inv e' := by
      let d := Nat.gcd p_inv e'
      have hd_pinv : d ∣ p_inv := Nat.gcd_dvd_left p_inv e'
      have hd_e' : d ∣ e' := Nat.gcd_dvd_right p_inv e'
      have hmod_d : p * p_inv ≡ 1 [MOD d] := hinv.of_dvd hd_e'
      have hd_mul : d ∣ p * p_inv := dvd_mul_of_dvd_right hd_pinv p
      have h0 : (p * p_inv) % d = 0 := Nat.mod_eq_zero_of_dvd hd_mul
      have h1 : 1 % d = 0 := by rw [← h0]; exact hmod_d.symm
      exact Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero h1)
    have hcop_prod : Nat.Coprime (p_inv * T') e' := hcop_pinv.mul_left hcop_eT.symm
    refine ⟨hcop_prod, ?_⟩
    have hgdvd_s : ∀ s ∈ Finset.Icc 1 S, e ∣ (T - p * s) → g ∣ s := by
      intro s hsI he_sub
      have hs_le : p * s ≤ T := (Nat.mul_le_mul_left p (Finset.mem_Icc.mp hsI).2).trans hS
      have hg_sub : g ∣ (T - p * s) := dvd_trans (Nat.gcd_dvd_left e T) he_sub
      have hg_ps : g ∣ p * s := by
        have h1 : g ∣ T - (T - p * s) := Nat.dvd_sub (Nat.gcd_dvd_right e T) hg_sub
        rwa [Nat.sub_sub_self hs_le] at h1
      exact hcop_pg.symm.dvd_of_dvd_mul_left hg_ps
    have hmod_u : ∀ u ∈ Finset.Icc 1 (S / g),
        e ∣ (T - p * (g * u)) ↔ u ≡ p_inv * T' [MOD e'] := by
      intro u huI
      have hu_le : g * u ≤ S := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hg_pos).mp (Finset.mem_Icc.mp huI).2
      have hpgu_le : p * (g * u) ≤ T := (Nat.mul_le_mul_left p hu_le).trans hS
      have hpu_le_T' : p * u ≤ T' := by
        have h1 : g * (p * u) ≤ g * T' := by linarith [hg_T, show g * (p * u) = p * (g * u) by ring]
        exact Nat.le_of_mul_le_mul_left h1 hg_pos
      have hsub_eq : T - p * (g * u) = g * (T' - p * u) := by
        rw [Nat.mul_sub_left_distrib, hg_T, show g * (p * u) = p * (g * u) by ring]
      rw [hsub_eq, ← hg_e, mul_dvd_mul_iff_left (by omega : g ≠ 0)]
      haveI : NeZero e' := ⟨(by omega : e' ≠ 0)⟩
      have hz_iff : e' ∣ (T' - p * u) ↔ p * u ≡ T' [MOD e'] := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpu_le_T', sub_eq_zero, eq_comm,
          ZMod.natCast_eq_natCast_iff]
      rw [hz_iff]
      constructor
      · intro hpu
        have h1 : (p * p_inv) * u ≡ p_inv * T' [MOD e'] := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hpu.mul_left p_inv
        have h2 : 1 * u ≡ (p * p_inv) * u [MOD e'] := hinv.symm.mul_right u
        rw [one_mul] at h2
        exact h2.trans h1
      · intro hu_mod
        have h1 : p * u ≡ (p * p_inv) * T' [MOD e'] := by
          simpa [mul_assoc] using hu_mod.mul_left p
        have h2 : (p * p_inv) * T' ≡ 1 * T' [MOD e'] := hinv.mul_right T'
        rw [one_mul] at h2
        exact h1.trans h2
    have hbij :
        (∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s ∧ e ∣ (T - p * s)), (μ s : ℝ)) =
          ∑ u ∈ (Finset.Icc 1 (S / g)).filter (fun u => ¬ p ∣ u ∧ u ≡ p_inv * T' [MOD e']),
            (μ (g * u) : ℝ) := by
      refine Finset.sum_nbij' (fun s => s / g) (fun u => g * u) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsI, hnp_s, he_sub⟩
        rcases Finset.mem_Icc.mp hsI with ⟨_, hsS⟩
        have hgs : g ∣ s := hgdvd_s s hsI he_sub
        have hmul : g * (s / g) = s := Nat.mul_div_cancel' hgs
        have hu1 : 1 ≤ s / g := by
          by_contra h0
          have hz : s / g = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz, mul_zero] at hmul; omega
        have huI : s / g ∈ Finset.Icc 1 (S / g) :=
          Finset.mem_Icc.mpr ⟨hu1, Nat.div_le_div_right hsS⟩
        have hnp_u : ¬ p ∣ (s / g) := fun hpu => hnp_s (hmul ▸ dvd_mul_of_dvd_right hpu g)
        exact Finset.mem_filter.mpr ⟨huI, hnp_u, (hmod_u (s / g) huI).mp (hmul ▸ he_sub)⟩
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huI, hnp_u, humod⟩
        rcases Finset.mem_Icc.mp huI with ⟨hu1, huS⟩
        have hgu_S : g * u ≤ S := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hg_pos).mp huS
        have hnp_gu : ¬ p ∣ (g * u) := fun hp_gu =>
          (hp.dvd_mul.mp hp_gu).elim hpg hnp_u
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos hu1, hgu_S⟩, hnp_gu, (hmod_u u huI).mpr humod⟩
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsI, _, he_sub⟩
        exact Nat.mul_div_cancel' (hgdvd_s s hsI he_sub)
      · intro u _
        exact Nat.mul_div_cancel_left u hg_pos
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsI, _, he_sub⟩
        rw [Nat.mul_div_cancel' (hgdvd_s s hsI he_sub)]
    rw [hbij]
    by_cases hsq_g : Squarefree g
    · have hsplit := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 (S / g)).filter (fun u => ¬ p ∣ u ∧ u ≡ p_inv * T' [MOD e']))
        (fun u => Nat.Coprime u g) (fun u => (μ (g * u) : ℝ))).symm
      rw [hsplit]
      have hnot_cop_zero :
          (∑ u ∈ ((Finset.Icc 1 (S / g)).filter (fun u => ¬ p ∣ u ∧ u ≡ p_inv * T' [MOD e'])).filter
              (fun u => ¬ Nat.Coprime u g), (μ (g * u) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hncop : ¬ Nat.Coprime u g := (Finset.mem_filter.mp hu).2
        have hgcd_ne1 : Nat.gcd u g ≠ 1 := hncop
        let q := (Nat.gcd u g).minFac
        have hq_pr : q.Prime := Nat.minFac_prime hgcd_ne1
        have hq_gcd : q ∣ Nat.gcd u g := Nat.minFac_dvd (Nat.gcd u g)
        have hqu : q ∣ u := dvd_trans hq_gcd (Nat.gcd_dvd_left u g)
        have hqg : q ∣ g := dvd_trans hq_gcd (Nat.gcd_dvd_right u g)
        have hnsq : ¬ Squarefree (g * u) := fun hsq =>
          hq_pr.not_isUnit (hsq q (mul_dvd_mul hqg hqu))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        simp
      rw [hnot_cop_zero, add_zero, Finset.mul_sum]
      have hfeq :
          ((Finset.Icc 1 (S / g)).filter (fun u => ¬ p ∣ u ∧ u ≡ p_inv * T' [MOD e'])).filter
              (fun u => Nat.Coprime u g) =
            (Finset.Icc 1 (S / g)).filter
              (fun u => Nat.Coprime u (p * g) ∧ u ≡ p_inv * T' [MOD e']) := by
        ext u
        simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
        have hup_iff : ¬ p ∣ u ↔ Nat.Coprime u p :=
          ⟨fun h => (hp.coprime_iff_not_dvd.mpr h).symm,
            fun h => hp.coprime_iff_not_dvd.mp h.symm⟩
        rw [hup_iff]
        tauto
      rw [hfeq]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcop_ug : Nat.Coprime u g :=
        (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hu).2.1).2
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ug.symm]
      push_cast
      rfl
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq_g]
      simp only [Int.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hnsq_gu : ¬ Squarefree (g * u) := fun hsq =>
        hsq_g (hsq.squarefree_of_dvd (dvd_mul_right g u))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq_gu]
      simp

/-! ## §3. Unimodal Total Variation and Unconditional Power-Saving Payment -/

private lemma sum_Icc_mul_abel (a w : ℕ → ℝ) {S : ℕ} (hS : 1 ≤ S) :
    (∑ s ∈ Finset.Icc 1 S, a s * w s) =
      (∑ j ∈ Finset.Icc 1 S, a j) * w S +
        ∑ s ∈ Finset.Ico 1 S, (∑ j ∈ Finset.Icc 1 s, a j) * (w s - w (s + 1)) := by
  induction S, hS using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hk,
        Finset.sum_Icc_succ_top (by omega)]
      ring

private lemma abs_sum_Icc_mul_le_totalVariation (a w : ℕ → ℝ) {S : ℕ} (hS : 1 ≤ S)
    {B : ℝ} (hB : 0 ≤ B)
    (hpartial : ∀ m ∈ Finset.Icc 1 S, |∑ j ∈ Finset.Icc 1 m, a j| ≤ B) :
    |∑ s ∈ Finset.Icc 1 S, a s * w s| ≤
      B * (|w S| + ∑ s ∈ Finset.Ico 1 S, |w s - w (s + 1)|) := by
  rw [sum_Icc_mul_abel a w hS]
  have h1 : |(∑ j ∈ Finset.Icc 1 S, a j) * w S| ≤ B * |w S| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hpartial S (Finset.mem_Icc.mpr ⟨hS, le_rfl⟩)) (abs_nonneg _)
  have h2 : |∑ s ∈ Finset.Ico 1 S, (∑ j ∈ Finset.Icc 1 s, a j) * (w s - w (s + 1))| ≤
      B * ∑ s ∈ Finset.Ico 1 S, |w s - w (s + 1)| := by
    calc
      |∑ s ∈ Finset.Ico 1 S, (∑ j ∈ Finset.Icc 1 s, a j) * (w s - w (s + 1))|
        ≤ ∑ s ∈ Finset.Ico 1 S, |(∑ j ∈ Finset.Icc 1 s, a j) * (w s - w (s + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.Ico 1 S, B * |w s - w (s + 1)| := by
          refine Finset.sum_le_sum fun s hs => ?_
          rcases Finset.mem_Ico.mp hs with ⟨hs1, hsS⟩
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (hpartial s (Finset.mem_Icc.mpr ⟨hs1, hsS.le⟩)) (abs_nonneg _)
      _ = B * ∑ s ∈ Finset.Ico 1 S, |w s - w (s + 1)| := (Finset.mul_sum _ _ _).symm
  have htri := abs_add_le
    ((∑ j ∈ Finset.Icc 1 S, a j) * w S)
    (∑ s ∈ Finset.Ico 1 S, (∑ j ∈ Finset.Icc 1 s, a j) * (w s - w (s + 1)))
  linarith [hB]

private lemma unimodal_totalVariation_le_two_mul (w : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (s₀ : ℕ) {S : ℕ} (hS : 1 ≤ S)
    (hbnd : ∀ s, 0 ≤ w s ∧ w s ≤ L)
    (hinc : ∀ s, s + 1 ≤ s₀ → w s ≤ w (s + 1))
    (hdec : ∀ s, s₀ + 1 ≤ s → w (s + 1) ≤ w s) :
    |w S| + ∑ s ∈ Finset.Ico 1 S, |w s - w (s + 1)| ≤ 2 * L := by
  let E : ℕ → ℝ := fun k =>
    (∑ s ∈ Finset.Ico 1 k, |w s - w (s + 1)|) + (if k ≤ s₀ then 2 * L - w k else w k)
  have hE_le : ∀ k : ℕ, 1 ≤ k → E k ≤ 2 * L := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        dsimp only [E]
        rw [Finset.Ico_self, Finset.sum_empty, zero_add]
        split_ifs
        · linarith [(hbnd 1).1]
        · linarith [(hbnd 1).2, hL]
    | succ m hm ih =>
        have hstep : E (m + 1) ≤ E m := by
          dsimp only [E]
          rw [Finset.sum_Ico_succ_top hm]
          by_cases hm1 : m + 1 ≤ s₀
          · have hm0 : m ≤ s₀ := by omega
            rw [if_pos hm1, if_pos hm0]
            have hle := hinc m hm1
            rw [abs_of_nonpos (by linarith)]
            linarith
          · by_cases hm0 : m ≤ s₀
            · rw [if_neg hm1, if_pos hm0]
              rcases abs_cases (w m - w (m + 1)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
                linarith [(hbnd m).2, (hbnd (m + 1)).2]
            · have hm_ge : s₀ + 1 ≤ m := by omega
              rw [if_neg hm1, if_neg hm0]
              have hge := hdec m hm_ge
              rw [abs_of_nonneg (by linarith)]
              linarith
        exact hstep.trans ih
  have hdom : |w S| + ∑ s ∈ Finset.Ico 1 S, |w s - w (s + 1)| ≤ E S := by
    dsimp only [E]
    rw [abs_of_nonneg (hbnd S).1]
    split_ifs
    · linarith [(hbnd S).2]
    · linarith
  exact hdom.trans (hE_le S hS)

private lemma balancedArchimedeanDensity_bounds (X v : ℕ) :
    0 ≤ balancedArchimedeanDensity X v ∧ balancedArchimedeanDensity X v ≤ Real.log 2 := by
  unfold balancedArchimedeanDensity
  split_ifs with h1 h2
  · rcases h1 with ⟨hX1, hv_lo, hv_hi⟩
    have hX2_pos : 0 < (X : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hX1)
    have hlo : (1 : ℝ) ≤ (v : ℝ) / (X : ℝ) ^ 2 :=
      (one_le_div hX2_pos).mpr (by exact_mod_cast hv_lo)
    have hhi : (v : ℝ) / (X : ℝ) ^ 2 ≤ 2 :=
      (div_le_iff₀ hX2_pos).mpr (by exact_mod_cast hv_hi)
    exact ⟨Real.log_nonneg hlo, Real.log_le_log (lt_of_lt_of_le zero_lt_one hlo) hhi⟩
  · rcases h2 with ⟨hX1, hv_lo, hv_hi⟩
    have hv_pos : 0 < (v : ℝ) := by
      have : 0 < 2 * X ^ 2 := by positivity
      exact_mod_cast (lt_trans this hv_lo)
    have hlo : (1 : ℝ) ≤ 4 * (X : ℝ) ^ 2 / (v : ℝ) :=
      (one_le_div hv_pos).mpr (by exact_mod_cast hv_hi)
    have hhi : 4 * (X : ℝ) ^ 2 / (v : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hv_pos]
      have hcast : 2 * (X : ℝ) ^ 2 < (v : ℝ) := by exact_mod_cast hv_lo
      linarith
    exact ⟨Real.log_nonneg hlo, Real.log_le_log (lt_of_lt_of_le zero_lt_one hlo) hhi⟩
  · exact ⟨le_rfl, Real.log_nonneg one_le_two⟩

private lemma balancedArchimedeanDensity_mono_low (X : ℕ) {v₁ v₂ : ℕ}
    (h12 : v₁ ≤ v₂) (h2 : v₂ ≤ 2 * X ^ 2) :
    balancedArchimedeanDensity X v₁ ≤ balancedArchimedeanDensity X v₂ := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [balancedArchimedeanDensity]
  have hnot1 : ¬ (1 ≤ X ∧ 2 * X ^ 2 < v₁ ∧ v₁ ≤ 4 * X ^ 2) := fun h => by omega
  have hnot2 : ¬ (1 ≤ X ∧ 2 * X ^ 2 < v₂ ∧ v₂ ≤ 4 * X ^ 2) := fun h => by omega
  by_cases hv₁ : X ^ 2 ≤ v₁
  · have hv₂ : X ^ 2 ≤ v₂ := hv₁.trans h12
    unfold balancedArchimedeanDensity
    rw [if_pos ⟨hX, hv₁, h12.trans h2⟩, if_pos ⟨hX, hv₂, h2⟩]
    have hX2_pos : 0 < (X : ℝ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hX)
    have hv₁_pos : 0 < (v₁ : ℝ) := by
      have : 1 ≤ v₁ := (Nat.pow_pos hX).trans hv₁
      exact_mod_cast this
    exact Real.log_le_log (div_pos hv₁_pos hX2_pos)
      (div_le_div_of_nonneg_right (by exact_mod_cast h12) hX2_pos.le)
  · have hlow1 : balancedArchimedeanDensity X v₁ = 0 := by
      unfold balancedArchimedeanDensity
      rw [if_neg (fun h => hv₁ h.2.1), if_neg hnot1]
    rw [hlow1]
    exact (balancedArchimedeanDensity_bounds X v₂).1

private lemma balancedArchimedeanDensity_anti_high (X : ℕ) {v₁ v₂ : ℕ}
    (h1 : 2 * X ^ 2 ≤ v₁) (h12 : v₁ ≤ v₂) :
    balancedArchimedeanDensity X v₂ ≤ balancedArchimedeanDensity X v₁ := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [balancedArchimedeanDensity]
  rcases eq_or_lt_of_le h1 with rfl | h1_gt
  · have hpeak : balancedArchimedeanDensity X (2 * X ^ 2) = Real.log 2 := by
      have hX2_le : X ^ 2 ≤ 2 * X ^ 2 := by omega
      have hX2_ne : (X : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos (by exact_mod_cast hX)).ne'
      unfold balancedArchimedeanDensity
      rw [if_pos ⟨hX, hX2_le, le_rfl⟩]
      congr 1
      push_cast
      exact mul_div_cancel_right₀ 2 hX2_ne
    rw [hpeak]
    exact (balancedArchimedeanDensity_bounds X v₂).2
  · by_cases hv₂ : v₂ ≤ 4 * X ^ 2
    · have hv₁_hi : v₁ ≤ 4 * X ^ 2 := h12.trans hv₂
      have hv₂_gt : 2 * X ^ 2 < v₂ := lt_of_lt_of_le h1_gt h12
      unfold balancedArchimedeanDensity
      rw [if_neg (fun h => by omega), if_pos ⟨hX, hv₂_gt, hv₂⟩,
        if_neg (fun h => by omega), if_pos ⟨hX, h1_gt, hv₁_hi⟩]
      have hv₁_pos : 0 < (v₁ : ℝ) := by
        have : 0 < 2 * X ^ 2 := by positivity
        exact_mod_cast (lt_trans this h1_gt)
      have hv₂_pos : 0 < (v₂ : ℝ) := lt_of_lt_of_le hv₁_pos (by exact_mod_cast h12)
      have h4X2_pos : 0 < 4 * (X : ℝ) ^ 2 := by
        have : 0 < (X : ℝ) := by exact_mod_cast hX
        positivity
      exact Real.log_le_log (div_pos h4X2_pos hv₂_pos)
        (div_le_div_of_nonneg_left h4X2_pos.le hv₁_pos (by exact_mod_cast h12))
    · have hhigh2 : balancedArchimedeanDensity X v₂ = 0 := by
        unfold balancedArchimedeanDensity
        rw [if_neg (fun h => by omega), if_neg (fun h => hv₂ h.2.2)]
      rw [hhigh2]
      exact (balancedArchimedeanDensity_bounds X v₁).1

/-- **Unimodal Discrete Total-Variation Bound on `s ↦ ρ_X(T - p s)`:**
for all `X, T, p : ℕ` and `S ≥ 1`, setting `w(s) = ρ_X(T - p s)`,
`|w(S)| + ∑_{1 ≤ s < S} |w(s) - w(s + 1)| ≤ 3 log 2`. -/
theorem dilatedProductDensity_totalVariation_le (X T p : ℕ) {S : ℕ} (hS : 1 ≤ S) :
    |balancedArchimedeanDensity X (T - p * S)| +
        ∑ s ∈ Finset.Ico 1 S,
          |balancedArchimedeanDensity X (T - p * s) -
            balancedArchimedeanDensity X (T - p * (s + 1))| ≤
      3 * Real.log 2 := by
  let w : ℕ → ℝ := fun s => balancedArchimedeanDensity X (T - p * s)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h2_le_3 : 2 * Real.log 2 ≤ 3 * Real.log 2 := by linarith
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · refine (unimodal_totalVariation_le_two_mul w hlog2_nn 0 hS
      (fun s => balancedArchimedeanDensity_bounds X _)
      (fun _ h => by omega)
      (fun s _ => ?_)).trans h2_le_3
    dsimp only [w]
    simp
  · by_cases hT : 2 * X ^ 2 ≤ T
    · let s₀ : ℕ := (T - 2 * X ^ 2) / p
      refine (unimodal_totalVariation_le_two_mul w hlog2_nn s₀ hS
        (fun s => balancedArchimedeanDensity_bounds X _) ?_ ?_).trans h2_le_3
      · intro s hs1
        have hps1 : p * (s + 1) ≤ T - 2 * X ^ 2 := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hp_pos).mp hs1
        have hv1 : 2 * X ^ 2 ≤ T - p * (s + 1) := by omega
        have hv12 : T - p * (s + 1) ≤ T - p * s :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_left p (Nat.le_succ s)) T
        exact balancedArchimedeanDensity_anti_high X hv1 hv12
      · intro s hs0
        have hps_gt : T - 2 * X ^ 2 < p * s := by
          by_contra hle
          push_neg at hle
          have hs_le : s ≤ s₀ := (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hle)
          omega
        have hv_hi : T - p * s ≤ 2 * X ^ 2 := by omega
        have hv12 : T - p * (s + 1) ≤ T - p * s :=
          Nat.sub_le_sub_left (Nat.mul_le_mul_left p (Nat.le_succ s)) T
        exact balancedArchimedeanDensity_mono_low X hv12 hv_hi
    · refine (unimodal_totalVariation_le_two_mul w hlog2_nn 0 hS
        (fun s => balancedArchimedeanDensity_bounds X _)
        (fun _ h => by omega)
        (fun s _ => ?_)).trans h2_le_3
      have hv_hi : T - p * s ≤ 2 * X ^ 2 := (Nat.sub_le T (p * s)).trans (by omega)
      have hv12 : T - p * (s + 1) ≤ T - p * s :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left p (Nat.le_succ s)) T
      exact balancedArchimedeanDensity_mono_low X hv12 hv_hi

/-- **Unconditional Pointwise Stage-2 Power-Saving Bound on `C_{T, X, Q}(p)`:**
for every `ε > 0` there exists `C > 0` such that for all `X, T : ℕ`, `Q ≥ 1`, and primes `p`
with `¬(p ∣ T)`,
`|C_{T, X, Q}(p)| ≤ C Q^(1 + ε) p^(2 ε) ((T / p) + 1)^(139987 / 160000 + ε)`. -/
theorem exists_abs_coherentRamanujanCorrection_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X T : ℕ) {Q : ℕ}, 1 ≤ Q → ∀ {p : ℕ}, p.Prime → ¬ p ∣ T →
      |coherentRamanujanCorrection T X Q p| ≤
        C * (Q : ℝ) ^ (1 + ε) * (p : ℝ) ^ (2 * ε) *
          (((T / p : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) := by
  obtain ⟨C₁, hC₁_pos, hprog⟩ :=
    Parity.exists_uniform_abs_sum_coprime_moebius_progression_le hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨3 * Real.log 2 * C₁, by positivity, fun X T {Q} hQ {p} hp hpT => ?_⟩
  let S : ℕ := (T - 1) / p
  rcases Nat.eq_zero_or_pos S with hS0 | hS_pos
  · unfold coherentRamanujanCorrection
    have hempty : (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s) = ∅ := by
      rw [hS0]; simp
    dsimp only [S] at hempty
    rw [hempty, Finset.sum_empty, abs_zero]
    positivity
  have hpS_lt_T : p * S < T := by
    have hT_ge1 : 1 ≤ T := by
      by_contra h0
      have hz : T = 0 := by omega
      dsimp only [S] at hS_pos
      rw [hz] at hS_pos; simp at hS_pos
    have hmul : p * S ≤ T - 1 := Nat.mul_div_le (T - 1) p
    omega
  have hS_le_Tp : S ≤ T / p := Nat.div_le_div_right (Nat.sub_le T 1)
  let c_e : ℕ → ℝ := fun e => ∑ k ∈ Finset.Icc 1 (Q / e), (μ k : ℝ) / (k : ℝ)
  have hexpand :
      coherentRamanujanCorrection T X Q p =
        ∑ e ∈ Finset.Icc 1 Q,
          c_e e *
            ∑ s ∈ Finset.Icc 1 S,
              (if ¬ p ∣ s ∧ e ∣ (T - p * s) then (μ s : ℝ) else 0) *
                balancedArchimedeanDensity X (T - p * s) := by
    unfold coherentRamanujanCorrection
    have hterm : ∀ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s),
        (μ s : ℝ) * balancedArchimedeanDensity X (T - p * s) * ramanujanTruncation Q (T - p * s) =
          ∑ e ∈ Finset.Icc 1 Q,
            c_e e * ((if e ∣ (T - p * s) then (μ s : ℝ) else 0) *
              balancedArchimedeanDensity X (T - p * s)) := by
      intro s hs
      have hs_le : s ≤ S := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
      have hps_lt : p * s < T := (Nat.mul_le_mul_left p hs_le).trans_lt hpS_lt_T
      have hv1 : 1 ≤ T - p * s := by omega
      rw [ramanujanTruncation_eq_sum_dvd_moebiusRecip Q hv1, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [c_e]
      split_ifs <;> ring
    calc
      (∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s),
          (μ s : ℝ) * balancedArchimedeanDensity X (T - p * s) *
            ramanujanTruncation Q (T - p * s))
        = ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s),
            ∑ e ∈ Finset.Icc 1 Q,
              c_e e * ((if e ∣ (T - p * s) then (μ s : ℝ) else 0) *
                balancedArchimedeanDensity X (T - p * s)) :=
          Finset.sum_congr rfl hterm
      _ = ∑ e ∈ Finset.Icc 1 Q,
            ∑ s ∈ (Finset.Icc 1 S).filter (fun s => ¬ p ∣ s),
              c_e e * ((if e ∣ (T - p * s) then (μ s : ℝ) else 0) *
                balancedArchimedeanDensity X (T - p * s)) := Finset.sum_comm
      _ = ∑ e ∈ Finset.Icc 1 Q,
            c_e e *
              ∑ s ∈ Finset.Icc 1 S,
                (if ¬ p ∣ s ∧ e ∣ (T - p * s) then (μ s : ℝ) else 0) *
                  balancedArchimedeanDensity X (T - p * s) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.mul_sum, Finset.sum_filter]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hnp : ¬ p ∣ s
          · rw [if_pos hnp]
            by_cases hed : e ∣ (T - p * s)
            · rw [if_pos hed, if_pos ⟨hnp, hed⟩]
            · rw [if_neg hed, if_neg (fun h => hed h.2)]
          · rw [if_neg hnp, if_neg (fun h => hnp h.1), zero_mul]
  rw [hexpand]
  let B₀ : ℝ := C₁ * (Q : ℝ) ^ ε * (p : ℝ) ^ (2 * ε) *
    (((T / p : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε)
  have hB₀_nn : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have he_bound : ∀ e ∈ Finset.Icc 1 Q,
      |c_e e *
          ∑ s ∈ Finset.Icc 1 S,
            (if ¬ p ∣ s ∧ e ∣ (T - p * s) then (μ s : ℝ) else 0) *
              balancedArchimedeanDensity X (T - p * s)| ≤
        3 * Real.log 2 * B₀ := by
    intro e heI
    rcases Finset.mem_Icc.mp heI with ⟨he1, heQ⟩
    have hce_le : |c_e e| ≤ 1 := by
      dsimp only [c_e]
      exact abs_sum_moebius_div_le_one ((Nat.le_div_iff_mul_le he1).mpr (by linarith))
    have hpartial : ∀ m ∈ Finset.Icc 1 S,
        |∑ j ∈ Finset.Icc 1 m, (if ¬ p ∣ j ∧ e ∣ (T - p * j) then (μ j : ℝ) else 0)| ≤ B₀ := by
      intro m hmI
      have hm_le_S : m ≤ S := (Finset.mem_Icc.mp hmI).2
      have hpm_le_T : p * m ≤ T := ((Nat.mul_le_mul_left p hm_le_S).trans hpS_lt_T.le)
      rw [← Finset.sum_filter]
      rcases sum_moebius_dilated_dvd_eq hp hpT he1 hpm_le_T with ⟨hdvd_case, hndvd_case⟩
      by_cases hpe : p ∣ e
      · rw [hdvd_case hpe, abs_zero]
        exact hB₀_nn
      · let g := Nat.gcd e T
        let e' := e / g
        let T' := T / g
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left T he1
        have hg_e : g * e' = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e T)
        have he'_pos : 1 ≤ e' := by
          by_contra h0
          have hz : e' = 0 := by omega
          rw [hz, mul_zero] at hg_e; omega
        have hpe' : ¬ p ∣ e' := fun h => hpe (hg_e ▸ dvd_mul_of_dvd_right h g)
        have hcop_pe' : Nat.Coprime p e' := hp.coprime_iff_not_dvd.mpr hpe'
        haveI : NeZero e' := ⟨(by omega : e' ≠ 0)⟩
        obtain ⟨u_p, hu_p⟩ := (ZMod.isUnit_iff_coprime p e').mpr hcop_pe'
        let p_inv : ℕ := ((↑u_p⁻¹ : ZMod e')).val
        have hinv : p * p_inv ≡ 1 [MOD e'] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← hu_p]
          dsimp only [p_inv]
          rw [ZMod.natCast_zmod_val, Units.mul_inv, Nat.cast_one]
        rcases hndvd_case hpe hinv with ⟨hcop_c, hred⟩
        rw [hred, abs_mul]
        have hR_pos : 1 ≤ p * g := Nat.mul_pos hp.pos hg_pos
        have hstage := hprog he'_pos hcop_c hR_pos (m / g)
        have hepg_eq : e' * (p * g) = e * p := by
          calc
            e' * (p * g) = (g * e') * p := by ring
            _ = e * p := by rw [hg_e]
        have hepg_le : ((e' * (p * g) : ℕ) : ℝ) ^ ε ≤ (Q : ℝ) ^ ε * (p : ℝ) ^ (2 * ε) := by
          rw [hepg_eq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg e) (Nat.cast_nonneg p)]
          have he_pow : (e : ℝ) ^ ε ≤ (Q : ℝ) ^ ε :=
            Real.rpow_le_rpow (Nat.cast_nonneg e) (by exact_mod_cast heQ) hε.le
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
          have hp_pow : (p : ℝ) ^ ε ≤ (p : ℝ) ^ (2 * ε) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
          exact mul_le_mul he_pow hp_pow (by positivity) (by positivity)
        have hmg_le : (m / g : ℕ) ≤ T / p :=
          (Nat.div_le_self m g).trans (hm_le_S.trans hS_le_Tp)
        have hM_pow :
            (((m / g : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) ≤
              (((T / p : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) := by
          have hexp_nn : 0 ≤ Parity.stage2MoebiusExponent + ε := by
            unfold Parity.stage2MoebiusExponent; linarith
          exact Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmg_le 1) hexp_nn
        have hsub_le :
            C₁ * ((e' * (p * g) : ℕ) : ℝ) ^ ε *
                (((m / g : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) ≤ B₀ := by
          dsimp only [B₀]
          calc
            C₁ * ((e' * (p * g) : ℕ) : ℝ) ^ ε *
                (((m / g : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε)
              ≤ C₁ * ((Q : ℝ) ^ ε * (p : ℝ) ^ (2 * ε)) *
                  (((T / p : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left hepg_le hC₁_pos.le)
                  hM_pow (by positivity) (by positivity)
            _ = C₁ * (Q : ℝ) ^ ε * (p : ℝ) ^ (2 * ε) *
                  (((T / p : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) := by ring
        calc
          |(μ g : ℝ)| *
              |∑ u ∈ (Finset.Icc 1 (m / g)).filter
                  (fun u => Nat.Coprime u (p * g) ∧ u ≡ p_inv * T' [MOD e']), (μ u : ℝ)|
            ≤ 1 * (C₁ * ((e' * (p * g) : ℕ) : ℝ) ^ ε *
                (((m / g : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε)) :=
              mul_le_mul (abs_moebius_le_one_corr g) hstage (abs_nonneg _) zero_le_one
          _ = C₁ * ((e' * (p * g) : ℕ) : ℝ) ^ ε *
                (((m / g : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) := one_mul _
          _ ≤ B₀ := hsub_le
    have habel := abs_sum_Icc_mul_le_totalVariation
      (fun s => if ¬ p ∣ s ∧ e ∣ (T - p * s) then (μ s : ℝ) else 0)
      (fun s => balancedArchimedeanDensity X (T - p * s))
      hS_pos hB₀_nn hpartial
    have htv := dilatedProductDensity_totalVariation_le X T p hS_pos
    rw [abs_mul]
    calc
      |c_e e| *
          |∑ s ∈ Finset.Icc 1 S,
              (if ¬ p ∣ s ∧ e ∣ (T - p * s) then (μ s : ℝ) else 0) *
                balancedArchimedeanDensity X (T - p * s)|
        ≤ 1 * (B₀ * (|balancedArchimedeanDensity X (T - p * S)| +
            ∑ s ∈ Finset.Ico 1 S,
              |balancedArchimedeanDensity X (T - p * s) -
                balancedArchimedeanDensity X (T - p * (s + 1))|)) :=
          mul_le_mul hce_le habel (abs_nonneg _) zero_le_one
      _ ≤ 1 * (B₀ * (3 * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htv hB₀_nn) zero_le_one
      _ = 3 * Real.log 2 * B₀ := by ring
  have hQ_pos : 0 < (Q : ℝ) := by exact_mod_cast hQ
  calc
    |∑ e ∈ Finset.Icc 1 Q,
        c_e e *
          ∑ s ∈ Finset.Icc 1 S,
            (if ¬ p ∣ s ∧ e ∣ (T - p * s) then (μ s : ℝ) else 0) *
              balancedArchimedeanDensity X (T - p * s)|
      ≤ ∑ e ∈ Finset.Icc 1 Q,
          |c_e e *
            ∑ s ∈ Finset.Icc 1 S,
              (if ¬ p ∣ s ∧ e ∣ (T - p * s) then (μ s : ℝ) else 0) *
                balancedArchimedeanDensity X (T - p * s)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ Finset.Icc 1 Q, 3 * Real.log 2 * B₀ := Finset.sum_le_sum he_bound
    _ = (Q : ℝ) * (3 * Real.log 2 * B₀) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = (3 * Real.log 2 * C₁) * ((Q : ℝ) * (Q : ℝ) ^ ε) * (p : ℝ) ^ (2 * ε) *
          (((T / p : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) := by
        dsimp only [B₀]; ring
    _ = (3 * Real.log 2 * C₁) * (Q : ℝ) ^ (1 + ε) * (p : ℝ) ^ (2 * ε) *
          (((T / p : ℕ) : ℝ) + 1) ^ (Parity.stage2MoebiusExponent + ε) := by
        congr 3
        conv_lhs => rw [← Real.rpow_one (Q : ℝ), ← Real.rpow_add hQ_pos 1 ε]
        rw [Real.rpow_one]

/-- **Unconditional Pool-Summed `O((X + 1)^(15 / 8)) = o(X^2)` Coherent Ramanujan Correction Bound:**
there exists an unconditional constant `C_0 > 0` such that for all `X : ℕ`, `T ≤ 6 X^2`,
`1 ≤ Q` with `Q ≤ (X + 1)^(1 / 16)`, and every finite set `𝒫` of primes `p ≤ (X + 1)^(1 / 16)`
not dividing `T`,
`∑_{p ∈ 𝒫} |C_{T, X, Q}(p)| ≤ C_0 ((X : ℝ) + 1)^(15 / 8)`. -/
theorem exists_sum_pool_abs_coherentRamanujanCorrection_le_pow :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (X T : ℕ), T ≤ 6 * X ^ 2 →
      ∀ {Q : ℕ}, 1 ≤ Q → (Q : ℝ) ≤ ((X : ℝ) + 1) ^ (1 / 16 : ℝ) →
      ∀ (Pset : Finset ℕ),
        (∀ p ∈ Pset, p.Prime ∧ ¬ p ∣ T ∧ (p : ℝ) ≤ ((X : ℝ) + 1) ^ (1 / 16 : ℝ)) →
        (∑ p ∈ Pset, |coherentRamanujanCorrection T X Q p|) ≤
          C₀ * ((X : ℝ) + 1) ^ (15 / 8 : ℝ) := by
  let ε : ℝ := 1 / 320000
  have hε : 0 < ε := by dsimp only [ε]; norm_num
  obtain ⟨C, hC, hpt⟩ := exists_abs_coherentRamanujanCorrection_le hε
  let θ : ℝ := Parity.stage2MoebiusExponent + ε
  have hθ_pos : 0 < θ := by
    dsimp only [θ, ε]; unfold Parity.stage2MoebiusExponent; norm_num
  refine ⟨C * (7 : ℝ) ^ θ, by positivity, fun X T hT {Q} hQ hQ_ub Pset hP => ?_⟩
  let U : ℝ := (X : ℝ) + 1
  have hU_ge1 : 1 ≤ U := by dsimp only [U]; linarith [Nat.cast_nonneg X]
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hQ_pow : (Q : ℝ) ^ (1 + ε) ≤ U ^ ((1 / 16 : ℝ) * (1 + ε)) := by
    calc
      (Q : ℝ) ^ (1 + ε) ≤ (U ^ (1 / 16 : ℝ)) ^ (1 + ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_ub (by positivity)
      _ = U ^ ((1 / 16 : ℝ) * (1 + ε)) := (Real.rpow_mul hU_pos.le _ _).symm
  have hterm : ∀ p ∈ Pset,
      |coherentRamanujanCorrection T X Q p| ≤
        (C * (7 : ℝ) ^ θ) *
          U ^ ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ) := by
    intro p hp_mem
    rcases hP p hp_mem with ⟨hp_pr, hpT, hp_ub⟩
    have hbase := hpt X T hQ hp_pr hpT
    have hp_pow : (p : ℝ) ^ (2 * ε) ≤ U ^ ((1 / 16 : ℝ) * (2 * ε)) := by
      calc
        (p : ℝ) ^ (2 * ε) ≤ (U ^ (1 / 16 : ℝ)) ^ (2 * ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg p) hp_ub (by positivity)
        _ = U ^ ((1 / 16 : ℝ) * (2 * ε)) := (Real.rpow_mul hU_pos.le _ _).symm
    have hTp_ub : ((T / p : ℕ) : ℝ) + 1 ≤ 7 * U ^ (2 : ℕ) := by
      have h1 : (T / p : ℕ) ≤ 6 * X ^ 2 := (Nat.div_le_self T p).trans hT
      have h2 : ((T / p : ℕ) : ℝ) ≤ 6 * (X : ℝ) ^ 2 := by exact_mod_cast h1
      dsimp only [U]
      nlinarith [Nat.cast_nonneg X]
    have hTp_pow : (((T / p : ℕ) : ℝ) + 1) ^ θ ≤ (7 : ℝ) ^ θ * U ^ (2 * θ) := by
      calc
        (((T / p : ℕ) : ℝ) + 1) ^ θ ≤ (7 * U ^ (2 : ℕ)) ^ θ :=
          Real.rpow_le_rpow (by positivity) hTp_ub hθ_pos.le
        _ = (7 : ℝ) ^ θ * (U ^ (2 : ℕ)) ^ θ :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ = (7 : ℝ) ^ θ * U ^ (2 * θ) := by
          rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU_pos.le]
          norm_num
    calc
      |coherentRamanujanCorrection T X Q p|
        ≤ C * (Q : ℝ) ^ (1 + ε) * (p : ℝ) ^ (2 * ε) * (((T / p : ℕ) : ℝ) + 1) ^ θ := hbase
      _ ≤ C * U ^ ((1 / 16 : ℝ) * (1 + ε)) * U ^ ((1 / 16 : ℝ) * (2 * ε)) *
            ((7 : ℝ) ^ θ * U ^ (2 * θ)) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hQ_pow hC.le)
              hp_pow (by positivity) (by positivity))
            hTp_pow (by positivity) (by positivity)
      _ = (C * (7 : ℝ) ^ θ) *
            (U ^ ((1 / 16 : ℝ) * (1 + ε)) * U ^ ((1 / 16 : ℝ) * (2 * ε)) * U ^ (2 * θ)) := by
          ring
      _ = (C * (7 : ℝ) ^ θ) *
            U ^ ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ) := by
          rw [← Real.rpow_add hU_pos, ← Real.rpow_add hU_pos]
  have hcard_P : (Pset.card : ℝ) ≤ U ^ (1 / 16 : ℝ) := by
    have hsub : Pset ⊆ Finset.Icc 1 ⌊U ^ (1 / 16 : ℝ)⌋₊ := by
      intro p hp_mem
      rcases hP p hp_mem with ⟨hp_pr, _, hp_ub⟩
      exact Finset.mem_Icc.mpr ⟨hp_pr.one_le, Nat.le_floor hp_ub⟩
    calc
      (Pset.card : ℝ) ≤ ((Finset.Icc 1 ⌊U ^ (1 / 16 : ℝ)⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = (⌊U ^ (1 / 16 : ℝ)⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ U ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hexp_le :
      (1 / 16 : ℝ) + ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ) ≤ 15 / 8 := by
    dsimp only [θ, ε]
    unfold Parity.stage2MoebiusExponent
    norm_num
  calc
    (∑ p ∈ Pset, |coherentRamanujanCorrection T X Q p|)
      ≤ ∑ _p ∈ Pset,
          (C * (7 : ℝ) ^ θ) *
            U ^ ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ) :=
        Finset.sum_le_sum hterm
    _ = (Pset.card : ℝ) *
          ((C * (7 : ℝ) ^ θ) *
            U ^ ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ U ^ (1 / 16 : ℝ) *
          ((C * (7 : ℝ) ^ θ) *
            U ^ ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ)) :=
        mul_le_mul_of_nonneg_right hcard_P (by positivity)
    _ = (C * (7 : ℝ) ^ θ) *
          (U ^ (1 / 16 : ℝ) *
            U ^ ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ)) := by
        ring
    _ = (C * (7 : ℝ) ^ θ) *
          U ^ ((1 / 16 : ℝ) + ((1 / 16 : ℝ) * (1 + ε) + (1 / 16 : ℝ) * (2 * ε) + 2 * θ)) := by
        rw [← Real.rpow_add hU_pos]
    _ ≤ (C * (7 : ℝ) ^ θ) * U ^ (15 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU_ge1 hexp_le) (by positivity)

end
end GaloisForLFunctions.Goldbach.Dilation

#print axioms GaloisForLFunctions.Goldbach.Dilation.abs_sum_moebius_div_le_one
#print axioms GaloisForLFunctions.Goldbach.Dilation.ramanujanTruncation_eq_sum_dvd_moebiusRecip
#print axioms GaloisForLFunctions.Goldbach.Dilation.two_term_mask_truncation_false_witness
#print axioms GaloisForLFunctions.Goldbach.Dilation.sum_moebius_coprime_prime_eq_tower
#print axioms GaloisForLFunctions.Goldbach.Dilation.sum_moebius_dilated_dvd_eq
#print axioms GaloisForLFunctions.Goldbach.Dilation.dilatedProductDensity_totalVariation_le
#print axioms GaloisForLFunctions.Goldbach.Dilation.exists_abs_coherentRamanujanCorrection_le
#print axioms GaloisForLFunctions.Goldbach.Dilation.exists_sum_pool_abs_coherentRamanujanCorrection_le_pow
