import GaloisForLFunctions.RHTower.Sieve.VaughanTypeIIEstimate

/-!
# Zero-Type-II Square-Root Vaughan Decomposition, Dirichlet-Ring Leibniz–Selberg Collapse, Sub-`√M` Cofactor-Switched Hyperbola Law, and Sharp `Ω ≤ 3` vs. `Ω = 4` Boundary

At the symmetric square-root cutoff `U = V = D := ⌊√M⌋`, Vaughan's Type-II piece
`typeIILong D * typeIIShort D` vanishes identically across `1 ≤ n ≤ M < (D + 1)²`, reducing `Λ(n)`
on `(D, M]` purely to the Type-I difference
`Λ(n) = (log * μ_{≤ D})(n) - (ζ * (μ_{≤ D} * Λ_{≤ D}))(n)`.
Can truncating the inner convolution `μ_{≤ D} * Λ_{≤ D}` at the square-root modulus horizon `m ≤ D`
yield a pure level-`⌊√(2 N)⌋` Type-I prime minorant `V^low_D(n) ≤ Λ(n)` across the dyadic octave
`n ∈ (N, 2 N]`?

This module proves the exact Leibniz–Selberg collapse of `V^low_D`, establishes the cofactor-switched
hyperbola identity for the remaining supra-`√M` divisor shell, and locates the sharp minorancy
breakdown between `Ω(n) ≤ 3` and `Ω(n) = 4`:

1. **Dirichlet-ring logarithmic derivation, Selberg's convolution identity, and Leibniz collapse
   (`derivAF`, `derivAF_mul`, `moebius_mul_vonMangoldt_eq_neg_derivAF`,
   `truncAF_truncMoebius_mul_truncVonMangoldt`, `vaughanLowTypeI_eq_derivAF`,
   `vaughanLowTypeI_apply_of_two_le`):**
   - `(derivAF f)(n) = f(n) log n` is a derivation on `ArithmeticFunction ℝ`, proving
     `μ * Λ = -derivAF μ` directly from `μ * ζ = 1` and `Λ * ζ = log`.
   - Consequently `truncAF (μ_{≤ D} * Λ_{≤ D}) D = -derivAF μ_{≤ D}` and
     `vaughanLowTypeI D = derivAF (ζ * μ_{≤ D})`, so for every `n ≥ 2`,
     `vaughanLowTypeI D n = (log n) * ∑_{d ∣ n, d ≤ D} μ(d) = -(log n) * typeIIShort D n`.

2. **Identical zero-Type-II square-root Vaughan decomposition & sub-`√M` cofactor switching
   (`typeIILong_mul_typeIIShort_apply_eq_zero_of_lt`,
   `vonMangoldt_eq_vaughanLowTypeI_sub_supraSqrtHyperbola`,
   `goldbach_supraSqrtHyperbola_cofactor_switch_eq`):**
   - For all `n < (U + 1) * (V + 1)`, `(typeIILong U * typeIIShort V) n = 0`.
   - At `D = ⌊√M⌋`, every `n ∈ (D, M]` satisfies
     `Λ(n) = vaughanLowTypeI D n - ∑_{m ∣ n, m > D} (μ_{≤ D} * Λ_{≤ D})(m)`, and summing against
     `u(M - n)` across `n ∈ Ioc D (M - 1)` switches `n = k * m` into a sub-`√M` cofactor sum
     `1 ≤ k ≤ D`.

3. **Sharp `Ω(n) ≤ 3` nonpositivity vs. `Ω(n) = 4` `+3 log n` quartic-prime spoofing on `(N, 2 N]`
   (`vaughanLowTypeI_prime_eq`, `vaughanLowTypeI_prime_pow_eq_zero`,
   `vaughanLowTypeI_semiprime_eq`, `vaughanLowTypeI_three_primes_nonpos`,
   `vaughanLowTypeI_four_primes_eq_three_log`,
   `exists_dyadic_quartic_vaughanLowTypeI_spoofer`):**
   - At `D = ⌊√(2 N)⌋`, `vaughanLowTypeI D` equals `log q` on primes `q > D`, `0` on all prime
     powers `p^k` (`k ≥ 2`, `p ≤ D`) and mixed semiprimes `p₁ q` (`p₁ ≤ D < q`), `-log(p₁ p₂) < 0`
     on balanced semiprimes `p₁ p₂ > D` (`p₁ < p₂ ≤ D`), and `≤ 0` on all 3-prime products
     `p₁ p₂ p₃ ∈ (N, 2 N]` (`N ≥ 9`).
   - Whenever four primes `p₁ < p₂ < p₃ < p₄` satisfy `p₃ p₄ ≤ D < p₁ p₂ p₃`,
     `vaughanLowTypeI D (p₁ p₂ p₃ p₄) = 3 log(p₁ p₂ p₃ p₄) > 0`, realized on `(N, 2 N]` whenever
     `y ≥ 3` and `y < p₁ < p₂ < p₃ < p₄ ≤ 2 y` satisfy `p₃ p₄ < 2 p₁ p₂` (in particular at
     `N = 96576`, `n = 13 · 17 · 19 · 23 = 96577`).
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Dirichlet-Ring Logarithmic Derivation, Selberg Identity, and Leibniz Collapse -/

/-- Logarithmic derivation `(derivAF f)(n) = f(n) log n` on `ArithmeticFunction ℝ`. -/
def derivAF (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log (n : ℝ), by simp⟩

@[simp] theorem derivAF_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    derivAF f n = f n * Real.log (n : ℝ) := rfl

theorem derivAF_one : derivAF (1 : ArithmeticFunction ℝ) = 0 := by
  ext n
  rw [derivAF_apply, ArithmeticFunction.zero_apply, ArithmeticFunction.one_apply]
  split_ifs with h
  · subst h; simp
  · simp

theorem derivAF_zeta : derivAF (zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  rw [derivAF_apply, ArithmeticFunction.log_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [RHTower.Sieve.zeta_real_apply_of_ne_zero hn, one_mul]

/-- **Leibniz derivation law on the Dirichlet convolution ring `ArithmeticFunction ℝ`:**
`derivAF (f * g) = derivAF f * g + f * derivAF g`. -/
theorem derivAF_mul (f g : ArithmeticFunction ℝ) :
    derivAF (f * g) = derivAF f * g + f * derivAF g := by
  ext n
  change (f * g) n * Real.log (n : ℝ) = (derivAF f * g) n + (f * derivAF g) n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
      sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp1 : p.1 ≠ 0 := fun h0 => hn (by rw [← hprod, h0, zero_mul])
    have hp2 : p.2 ≠ 0 := fun h0 => hn (by rw [← hprod, h0, mul_zero])
    have hlog : Real.log (n : ℝ) = Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ) := by
      rw [← hprod, Nat.cast_mul]
      exact Real.log_mul (Nat.cast_ne_zero.mpr hp1) (Nat.cast_ne_zero.mpr hp2)
    rw [derivAF_apply, derivAF_apply, hlog]
    ring

/-- **Selberg's convolution identity in `ArithmeticFunction ℝ`:**
`(moebius : ArithmeticFunction ℝ) * vonMangoldt = -derivAF (moebius : ArithmeticFunction ℝ)`. -/
theorem moebius_mul_vonMangoldt_eq_neg_derivAF :
    (moebius : ArithmeticFunction ℝ) * vonMangoldt =
      -derivAF (moebius : ArithmeticFunction ℝ) := by
  have h1 :
      derivAF (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) +
        (moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log = 0 := by
    have h0 : derivAF ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) = 0 := by
      rw [coe_moebius_mul_coe_zeta, derivAF_one]
    rwa [derivAF_mul, derivAF_zeta] at h0
  have h2 : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  have h3 : (vonMangoldt : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) =
      ArithmeticFunction.log := vonMangoldt_mul_zeta
  linear_combination
    (moebius : ArithmeticFunction ℝ) * h1 -
      (derivAF (moebius : ArithmeticFunction ℝ) +
        (moebius : ArithmeticFunction ℝ) * vonMangoldt) * h2 +
      (moebius : ArithmeticFunction ℝ) ^ 2 * h3

/-- Below `D`, `truncAF μ D * truncAF Λ D` coincides identically with `-derivAF (truncAF μ D)`. -/
theorem truncAF_truncMoebius_mul_truncVonMangoldt (D : ℕ) :
    RHTower.Sieve.truncAF
      (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D *
        RHTower.Sieve.truncAF vonMangoldt D) D =
      -derivAF (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D) := by
  ext m
  change RHTower.Sieve.truncAF
      (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D *
        RHTower.Sieve.truncAF vonMangoldt D) D m =
    -(derivAF (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D) m)
  rw [RHTower.Sieve.truncAF_apply, derivAF_apply, RHTower.Sieve.truncAF_apply]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · split_ifs with hmD
    · have hconv :
          (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D *
            RHTower.Sieve.truncAF vonMangoldt D) m =
            ((moebius : ArithmeticFunction ℝ) * vonMangoldt) m := by
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
        refine sum_congr rfl fun p hp => ?_
        have hprod : p.1 * p.2 = m := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp1_pos : 0 < p.1 :=
          Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hprod, h0, zero_mul])
        have hp2_pos : 0 < p.2 :=
          Nat.pos_of_ne_zero fun h0 => hm0 (by rw [← hprod, h0, mul_zero])
        have hp1_le : p.1 ≤ D :=
          (Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hprod.le.trans hmD)
        have hp2_le : p.2 ≤ D :=
          (Nat.le_mul_of_pos_left p.2 hp1_pos).trans (hprod.le.trans hmD)
        rw [RHTower.Sieve.truncAF_apply, RHTower.Sieve.truncAF_apply,
          if_pos hp1_le, if_pos hp2_le]
      rw [hconv, moebius_mul_vonMangoldt_eq_neg_derivAF]
      rfl
    · ring

/-- Level-`D` Type-I component of Vaughan's identity:
`log * μ_{≤ D} - ζ * truncAF (μ_{≤ D} * Λ_{≤ D}) D`. -/
def vaughanLowTypeI (D : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.log * RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D -
    (zeta : ArithmeticFunction ℝ) *
      RHTower.Sieve.truncAF
        (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D *
          RHTower.Sieve.truncAF vonMangoldt D) D

/-- **Exact Leibniz collapse of `vaughanLowTypeI D`:**
`vaughanLowTypeI D = derivAF (ζ * truncAF μ D)`. -/
theorem vaughanLowTypeI_eq_derivAF (D : ℕ) :
    vaughanLowTypeI D =
      derivAF ((zeta : ArithmeticFunction ℝ) *
        RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D) := by
  unfold vaughanLowTypeI
  rw [truncAF_truncMoebius_mul_truncVonMangoldt, derivAF_mul, derivAF_zeta]
  ring

/-- **Pointwise formula for `vaughanLowTypeI D n` (`n ≥ 2`):**
`vaughanLowTypeI D n = (log n) * ∑_{d ∣ n, d ≤ D} μ(d) = -(log n) * typeIIShort D n`. -/
theorem vaughanLowTypeI_apply_of_two_le (D : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    vaughanLowTypeI D n =
      Real.log (n : ℝ) * ∑ d ∈ n.divisors.filter (· ≤ D), ((moebius d : ℤ) : ℝ) ∧
    vaughanLowTypeI D n = -Real.log (n : ℝ) * RHTower.Sieve.typeIIShort D n := by
  rw [vaughanLowTypeI_eq_derivAF, derivAF_apply]
  have hzeta_conv :
      ((zeta : ArithmeticFunction ℝ) *
        RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D) n =
        ∑ d ∈ n.divisors.filter (· ≤ D), ((moebius d : ℤ) : ℝ) := by
    rw [coe_zeta_mul_apply, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    rw [RHTower.Sieve.truncAF_apply, ArithmeticFunction.intCoe_apply]
  have hshort :
      RHTower.Sieve.typeIIShort D n =
        -(((zeta : ArithmeticFunction ℝ) *
          RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D) n) := by
    unfold RHTower.Sieve.typeIIShort
    change (1 : ArithmeticFunction ℝ) n -
        ((zeta : ArithmeticFunction ℝ) *
          RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D) n = _
    rw [ArithmeticFunction.one_apply, if_neg (by omega), zero_sub]
  refine ⟨?_, ?_⟩
  · rw [hzeta_conv, mul_comm]
  · rw [hshort]
    ring

/-! ## §2. Zero-Type-II Square-Root Vaughan Decomposition & Sub-`√M` Cofactor Switching -/

/-- **Identical Type-II vanishing below `(U + 1) * (V + 1)`:**
for all `U, V, n : ℕ` with `n < (U + 1) * (V + 1)`, `(typeIILong U * typeIIShort V) n = 0`. -/
theorem typeIILong_mul_typeIIShort_apply_eq_zero_of_lt {U V n : ℕ}
    (hn : n < (U + 1) * (V + 1)) :
    (RHTower.Sieve.typeIILong U * RHTower.Sieve.typeIIShort V) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hprod, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hp2_pos : 1 ≤ p.2 :=
    Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hprod, h0, mul_zero])
  by_cases hp1U : p.1 ≤ U
  · unfold RHTower.Sieve.typeIILong
    rw [RHTower.Sieve.vonMangoldt_sub_truncAF_eq_zero hp1U, zero_mul]
  · have hp2V : p.2 ≤ V := by
      by_contra hnot
      have hle : (U + 1) * (V + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    unfold RHTower.Sieve.typeIIShort
    rw [RHTower.Sieve.one_sub_zeta_mul_truncAF_moebius_apply_eq_zero hp2_pos hp2V, mul_zero]

private lemma lt_succ_sqrt_mul_self (M : ℕ) :
    M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := by
  by_contra hnot
  have hle : Nat.sqrt M + 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
  omega

/-- **Zero-Type-II square-root Vaughan decomposition (`⌊√M⌋ < n ≤ M`):**
at `D = Nat.sqrt M`, Vaughan's Type-II remainder vanishes identically and
`Λ(n) = vaughanLowTypeI D n - ∑_{m ∣ n, m > D} (truncAF μ D * truncAF Λ D)(m)`. -/
theorem vonMangoldt_eq_vaughanLowTypeI_sub_supraSqrtHyperbola {M n : ℕ}
    (hDn : Nat.sqrt M < n) (hnM : n ≤ M) :
    (vonMangoldt : ArithmeticFunction ℝ) n =
      vaughanLowTypeI (Nat.sqrt M) n -
        ∑ m ∈ n.divisors.filter (fun m => Nat.sqrt M < m),
          (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) (Nat.sqrt M) *
            RHTower.Sieve.truncAF vonMangoldt (Nat.sqrt M)) m := by
  let D : ℕ := Nat.sqrt M
  have hv := RHTower.Sieve.vaughan_apply_of_gt (U := D) (V := D) hDn
  have hn_lt : n < (D + 1) * (D + 1) := lt_of_le_of_lt hnM (lt_succ_sqrt_mul_self M)
  have hII : ((vonMangoldt - RHTower.Sieve.truncAF vonMangoldt D) *
      (1 - (zeta : ArithmeticFunction ℝ) *
        RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D)) n = 0 :=
    typeIILong_mul_typeIIShort_apply_eq_zero_of_lt hn_lt
  rw [hII, add_zero] at hv
  let cD : ArithmeticFunction ℝ :=
    RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D *
      RHTower.Sieve.truncAF vonMangoldt D
  have hcomm :
      (zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF vonMangoldt D *
          RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D =
        (zeta : ArithmeticFunction ℝ) * cD := by
    dsimp only [cD]
    ring
  rw [hcomm] at hv
  have hsplit_c :
      ((zeta : ArithmeticFunction ℝ) * cD) n =
        ((zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF cD D) n +
          ∑ m ∈ n.divisors.filter (fun m => D < m), cD m := by
    rw [coe_zeta_mul_apply, coe_zeta_mul_apply, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [RHTower.Sieve.truncAF_apply]
    by_cases hm : m ≤ D
    · rw [if_pos hm, if_neg (by omega), add_zero]
    · rw [if_neg hm, if_pos (by omega), zero_add]
  have hlow :
      vaughanLowTypeI D n =
        (ArithmeticFunction.log * RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D) n -
          ((zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF cD D) n := rfl
  dsimp only [D, cD] at hv hsplit_c hlow ⊢
  linarith [hv, hsplit_c, hlow]

/-- **Sub-`√M` cofactor-switched Goldbach hyperbola identity (`M ≥ 2`):**
across `n ∈ Ioc ⌊√M⌋ (M - 1)`, reindexing `n = k * m` switches the supra-`⌊√M⌋` divisor shell
into a cofactor sum restricted to `1 ≤ k ≤ ⌊√M⌋`. -/
theorem goldbach_supraSqrtHyperbola_cofactor_switch_eq {M : ℕ} (hM : 2 ≤ M) (u : ℕ → ℝ) :
    let D := Nat.sqrt M
    let cD := RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D *
      RHTower.Sieve.truncAF vonMangoldt D
    ∑ n ∈ Ioc D (M - 1), u (M - n) * (vonMangoldt : ArithmeticFunction ℝ) n =
      (∑ n ∈ Ioc D (M - 1), u (M - n) * vaughanLowTypeI D n) -
        ∑ k ∈ Icc 1 D, ∑ m ∈ Ioc D ((M - 1) / k), u (M - k * m) * cD m := by
  dsimp only
  let D : ℕ := Nat.sqrt M
  let cD : ArithmeticFunction ℝ :=
    RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D *
      RHTower.Sieve.truncAF vonMangoldt D
  have hM_lt : M < (D + 1) * (D + 1) := lt_succ_sqrt_mul_self M
  have hpt : ∀ n ∈ Ioc D (M - 1),
      u (M - n) * (vonMangoldt : ArithmeticFunction ℝ) n =
        u (M - n) * vaughanLowTypeI D n -
          ∑ m ∈ n.divisors.filter (fun m => D < m), u (M - n) * cD m := by
    intro n hn
    obtain ⟨hDn, hnM1⟩ := mem_Ioc.mp hn
    rw [vonMangoldt_eq_vaughanLowTypeI_sub_supraSqrtHyperbola hDn (by omega),
      mul_sub, mul_sum]
  rw [sum_congr rfl hpt, sum_sub_distrib]
  congr 1
  change ∑ n ∈ Ioc D (M - 1), ∑ m ∈ n.divisors.filter (fun m => D < m), u (M - n) * cD m =
    ∑ k ∈ Icc 1 D, ∑ m ∈ Ioc D ((M - 1) / k), u (M - k * m) * cD m
  rw [← Finset.sum_sigma' (Ioc D (M - 1)) (fun n => n.divisors.filter (fun m => D < m))
        (fun n m => u (M - n) * cD m),
      ← Finset.sum_sigma' (Icc 1 D) (fun k => Ioc D ((M - 1) / k))
        (fun k m => u (M - k * m) * cD m)]
  refine Finset.sum_bij'
    (fun nm _ => ⟨nm.1 / nm.2, nm.2⟩)
    (fun km _ => ⟨km.1 * km.2, km.2⟩)
    (fun ⟨n, m⟩ hnm => by
      obtain ⟨hn, hm⟩ := mem_sigma.mp hnm
      obtain ⟨hDn, hn_hi⟩ := mem_Ioc.mp hn
      obtain ⟨hm_div, hDm⟩ := mem_filter.mp hm
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hm_div
      have hm_pos : 0 < m := by omega
      have hmk : (n / m) * m = n := Nat.div_mul_cancel hdvd
      have hk_pos : 1 ≤ n / m := by
        by_contra hk0
        have hz : n / m = 0 := by omega
        rw [hz, zero_mul] at hmk
        omega
      have hk_le : n / m ≤ D := by
        by_contra hgt
        have hsq : (D + 1) * (D + 1) ≤ (n / m) * m :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have hm_hi : m ≤ (M - 1) / (n / m) :=
        (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm, hmk]; exact hn_hi)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hk_pos, hk_le⟩, mem_Ioc.mpr ⟨hDm, hm_hi⟩⟩)
    (fun ⟨k, m⟩ hkm => by
      obtain ⟨hk, hm⟩ := mem_sigma.mp hkm
      obtain ⟨hk1, _⟩ := mem_Icc.mp hk
      obtain ⟨hDm, hm_hi⟩ := mem_Ioc.mp hm
      have hkm_gt : D < k * m :=
        lt_of_lt_of_le hDm (by simpa only [one_mul] using Nat.mul_le_mul_right m hk1)
      have hkm_le : k * m ≤ M - 1 := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hk1).mp hm_hi
      have hkm_ne0 : k * m ≠ 0 := by omega
      exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hkm_gt, hkm_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left m k, hkm_ne0⟩, hDm⟩⟩)
    (fun ⟨n, m⟩ hnm => by
      obtain ⟨_, hm⟩ := mem_sigma.mp hnm
      have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hm).1).1
      exact Sigma.ext (Nat.div_mul_cancel hdvd) HEq.rfl)
    (fun ⟨k, m⟩ hkm => by
      obtain ⟨_, hm⟩ := mem_sigma.mp hkm
      have hDm := (mem_Ioc.mp hm).1
      have hm_pos : 0 < m := by omega
      exact Sigma.ext (Nat.mul_div_left k hm_pos) HEq.rfl)
    (fun ⟨n, m⟩ hnm => by
      obtain ⟨_, hm⟩ := mem_sigma.mp hnm
      have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hm).1).1
      dsimp only
      rw [Nat.div_mul_cancel hdvd])

/-! ## §3. Sharp `Ω(n) ≤ 3` Nonpositivity vs. `Ω(n) = 4` `+3 log n` Quartic-Prime Spoofing -/

/-- **Prime evaluation (`1 ≤ D < q`):** `vaughanLowTypeI D q = log q`. -/
theorem vaughanLowTypeI_prime_eq {D q : ℕ} (hD : 1 ≤ D) (hq : q.Prime) (hDq : D < q) :
    vaughanLowTypeI D q = Real.log (q : ℝ) := by
  rw [(vaughanLowTypeI_apply_of_two_le D hq.two_le).1]
  have hsing : q.divisors.filter (· ≤ D) = {1} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdD⟩
      rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · rfl
      · omega
    · intro hd1
      rw [hd1]
      exact ⟨⟨one_dvd q, hq.ne_zero⟩, hD⟩
  rw [hsing, sum_singleton]
  simp

/-- **Identical prime-power annihilation (`p^k`, `k ≥ 2`, `p ≤ D`):**
`vaughanLowTypeI D (p ^ k) = 0` for every prime power `p^k` (`k ≥ 2`) with `p ≤ D`. -/
theorem vaughanLowTypeI_prime_pow_eq_zero {D p k : ℕ}
    (hp : p.Prime) (hk : 2 ≤ k) (hpD : p ≤ D) :
    vaughanLowTypeI D (p ^ k) = 0 := by
  have hpk2 : 2 ≤ p ^ k :=
    hp.two_le.trans (Nat.le_self_pow (by omega) p)
  rw [(vaughanLowTypeI_apply_of_two_le D hpk2).1]
  let S := (p ^ k).divisors.filter (· ≤ D)
  have h1_mem : 1 ∈ S :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero k hp.ne_zero⟩,
      le_trans hp.one_lt.le hpD⟩
  have hp_mem_er : p ∈ S.erase 1 := by
    refine mem_erase.mpr ⟨hp.ne_one, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, pow_ne_zero k hp.ne_zero⟩, hpD⟩⟩
    exact ⟨p ^ (k - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩
  have hrest_zero : ∀ d ∈ (S.erase 1).erase p, ((moebius d : ℤ) : ℝ) = 0 := by
    intro d hd
    obtain ⟨hd_nep, hd_er1⟩ := mem_erase.mp hd
    obtain ⟨hd_ne1, hd_S⟩ := mem_erase.mp hd_er1
    obtain ⟨hd_div, _⟩ := mem_filter.mp hd_S
    obtain ⟨hd_dvd, hpk_ne0⟩ := Nat.mem_divisors.mp hd_div
    have hnsq : ¬ Squarefree d := by
      have hq_pr : d.minFac.Prime := Nat.minFac_prime hd_ne1
      have hq_eq_p : d.minFac = p :=
        (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp (hq_pr.dvd_of_dvd_pow ((Nat.minFac_dvd d).trans hd_dvd))
      have hp_dvd_d : p ∣ d := hq_eq_p ▸ Nat.minFac_dvd d
      obtain ⟨m, rfl⟩ := hp_dvd_d
      have _hm_ne0 : m ≠ 0 := fun h0 => hpk_ne0 (zero_dvd_iff.mp (by rw [h0, mul_zero] at hd_dvd; exact hd_dvd))
      have hm_ne1 : m ≠ 1 := fun h1 => hd_nep (by rw [h1, mul_one])
      have hr_pr : m.minFac.Prime := Nat.minFac_prime hm_ne1
      have hr_eq_p : m.minFac = p :=
        (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp
          (hr_pr.dvd_of_dvd_pow (((Nat.minFac_dvd m).trans (dvd_mul_left m p)).trans hd_dvd))
      have hp_dvd_m : p ∣ m := hr_eq_p ▸ Nat.minFac_dvd m
      obtain ⟨t, rfl⟩ := hp_dvd_m
      intro hsq
      exact hp.not_isUnit (hsq p ⟨t, by ring⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero]
  have hsum_S : ∑ d ∈ S, ((moebius d : ℤ) : ℝ) = 0 := by
    rw [← Finset.sum_erase_add S _ h1_mem,
      ← Finset.sum_erase_add (S.erase 1) _ hp_mem_er,
      sum_eq_zero hrest_zero, zero_add, moebius_apply_prime hp]
    simp
  change Real.log (((p ^ k : ℕ) : ℝ)) * ∑ d ∈ S, ((moebius d : ℤ) : ℝ) = 0
  rw [hsum_S, mul_zero]

private lemma coprime_prime_prod_of_notMem {p : ℕ} {B : Finset ℕ}
    (hp : p.Prime) (hB : ∀ q ∈ B, q.Prime) (hp_not : p ∉ B) :
    Nat.Coprime p (∏ q ∈ B, q) := by
  refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  obtain ⟨q, hqB, hpq⟩ := hdvd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hB q hqB)).mp hpq
  exact hp_not (heq ▸ hqB)

private lemma moebius_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ((moebius (∏ p ∈ A, p) : ℤ) : ℝ) = (-1 : ℝ) ^ A.card := by
  revert hA
  induction A using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert p B hp_not ih =>
    intro hAB
    have hp : p.Prime := hAB p (mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hAB q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ B, q) := coprime_prime_prod_of_notMem hp hB hp_not
    rw [prod_insert hp_not, card_insert_of_notMem hp_not,
      isMultiplicative_moebius.map_mul_of_coprime hcop,
      Int.cast_mul, ih hB, moebius_apply_prime hp]
    push_cast
    rw [pow_add, pow_one]
    ring

private lemma sum_divisors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ T, p).divisors, f d = ∑ A ∈ T.powerset, f (∏ p ∈ A, p) := by
  revert hT f
  induction T using Finset.induction_on with
  | empty =>
    intro _ f
    simp
  | @insert p B hp_not ih =>
    intro hTB f
    have hp : p.Prime := hTB p (mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hTB q (mem_insert_of_mem hq)
    let M : ℕ := ∏ q ∈ B, q
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hB q hq).pos
    have hcop : Nat.Coprime p M := coprime_prime_prod_of_notMem hp hB hp_not
    rw [prod_insert hp_not]
    change ∑ d ∈ (p * M).divisors, f d = ∑ A ∈ (insert p B).powerset, f (∏ q ∈ A, q)
    rw [← Finset.sum_filter_add_sum_filter_not (p * M).divisors (fun d => p ∣ d) f,
      ← Finset.sum_filter_add_sum_filter_not (insert p B).powerset (fun A => p ∈ A)
        (fun A => f (∏ q ∈ A, q))]
    have hdiv_in :
        ∑ d ∈ ((p * M).divisors).filter (fun d => p ∣ d), f d =
          ∑ m ∈ M.divisors, f (p * m) := by
      refine Finset.sum_bij'
        (fun d _ => d / p)
        (fun m _ => p * m)
        (fun d hd => by
          obtain ⟨hd_div, k, rfl⟩ := mem_filter.mp hd
          obtain ⟨hpk_dvd, _⟩ := Nat.mem_divisors.mp hd_div
          rw [Nat.mul_div_right k hp.pos]
          exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hpk_dvd, hM_pos.ne'⟩)
        (fun m hm => by
          obtain ⟨hm_dvd, _⟩ := Nat.mem_divisors.mp hm
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨Nat.mul_dvd_mul_left p hm_dvd, (Nat.mul_pos hp.pos hM_pos).ne'⟩,
            dvd_mul_right p m⟩)
        (fun d hd => by
          obtain ⟨_, k, rfl⟩ := mem_filter.mp hd
          rw [Nat.mul_div_right k hp.pos])
        (fun m _ => Nat.mul_div_right m hp.pos)
        (fun d hd => by
          obtain ⟨_, k, rfl⟩ := mem_filter.mp hd
          rw [Nat.mul_div_right k hp.pos])
    have hdiv_out : ((p * M).divisors).filter (fun d => ¬ p ∣ d) = M.divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd_dvd, _⟩, hnd⟩
        have hdp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnd).symm
        exact ⟨hdp.dvd_of_dvd_mul_left hd_dvd, hM_pos.ne'⟩
      · rintro ⟨hd_dvd, _⟩
        refine ⟨⟨hd_dvd.trans (dvd_mul_left M p), (Nat.mul_pos hp.pos hM_pos).ne'⟩, ?_⟩
        intro hpd
        exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_refl p) (hpd.trans hd_dvd))
    have hpow_in :
        ∑ A ∈ ((insert p B).powerset).filter (fun A => p ∈ A), f (∏ q ∈ A, q) =
          ∑ C ∈ B.powerset, f (p * ∏ q ∈ C, q) := by
      refine Finset.sum_bij'
        (fun A _ => A.erase p)
        (fun C _ => insert p C)
        (fun A hA => by
          obtain ⟨hA_sub, _⟩ := mem_filter.mp hA
          have hsub := mem_powerset.mp hA_sub
          refine mem_powerset.mpr fun x hx => ?_
          obtain ⟨hx_ne, hxA⟩ := mem_erase.mp hx
          rcases mem_insert.mp (hsub hxA) with rfl | hxB
          · exact False.elim (hx_ne rfl)
          · exact hxB)
        (fun C hC => by
          have hsub := mem_powerset.mp hC
          refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, mem_insert_self p C⟩
          rcases mem_insert.mp hx with hxp | hxC
          · rw [hxp]; exact mem_insert_self p B
          · exact mem_insert_of_mem (hsub hxC))
        (fun A hA => insert_erase (mem_filter.mp hA).2)
        (fun C hC => by
          have hnp : p ∉ C := fun hpC => hp_not ((mem_powerset.mp hC) hpC)
          exact erase_insert hnp)
        (fun A hA => by
          have hpA : p ∈ A := (mem_filter.mp hA).2
          exact congrArg f (Finset.mul_prod_erase A (fun q => q) hpA).symm)
    have hpow_out : ((insert p B).powerset).filter (fun A => ¬ p ∈ A) = B.powerset := by
      ext A
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hsub, hnp⟩ x hx
        rcases mem_insert.mp (hsub hx) with rfl | hxB
        · exact False.elim (hnp hx)
        · exact hxB
      · intro hsub
        exact ⟨fun x hx => mem_insert_of_mem (hsub hx), fun hpA => hp_not (hsub hpA)⟩
    rw [hdiv_in, hdiv_out, hpow_in, hpow_out, ih hB (fun m => f (p * m)), ih hB f]

private lemma sum_divisors_le_moebius_prod_primes {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (D : ℕ) :
    ∑ d ∈ (∏ p ∈ T, p).divisors.filter (· ≤ D), ((moebius d : ℤ) : ℝ) =
      ∑ A ∈ T.powerset, (if (∏ p ∈ A, p) ≤ D then (-1 : ℝ) ^ A.card else 0) := by
  rw [sum_filter]
  have h1 := sum_divisors_prod_primes hT (fun d => if d ≤ D then ((moebius d : ℤ) : ℝ) else 0)
  rw [h1]
  refine sum_congr rfl fun A hA => ?_
  have hAT : A ⊆ T := mem_powerset.mp hA
  rw [moebius_prod_primes (fun p hp => hT p (hAT hp))]

private lemma sum_moebius_le_insert_notMem {p : ℕ} {B : Finset ℕ} (hp_not : p ∉ B) (D : ℕ) :
    ∑ A ∈ (insert p B).powerset,
        (if (∏ q ∈ A, q) ≤ D then (-1 : ℝ) ^ A.card else 0) =
      ∑ C ∈ B.powerset,
        ((if (∏ q ∈ C, q) ≤ D then (-1 : ℝ) ^ C.card else 0) -
          (if p * (∏ q ∈ C, q) ≤ D then (-1 : ℝ) ^ C.card else 0)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (insert p B).powerset (fun A => p ∈ A)
    (fun A => if (∏ q ∈ A, q) ≤ D then (-1 : ℝ) ^ A.card else 0)]
  have hin :
      ∑ A ∈ ((insert p B).powerset).filter (fun A => p ∈ A),
          (if (∏ q ∈ A, q) ≤ D then (-1 : ℝ) ^ A.card else 0) =
        -(∑ C ∈ B.powerset,
          (if p * (∏ q ∈ C, q) ≤ D then (-1 : ℝ) ^ C.card else 0)) := by
    rw [← sum_neg_distrib]
    refine Finset.sum_bij'
      (fun A _ => A.erase p)
      (fun C _ => insert p C)
      (fun A hA => by
        have hsub := mem_powerset.mp (mem_filter.mp hA).1
        refine mem_powerset.mpr fun x hx => ?_
        obtain ⟨hx_ne, hxA⟩ := mem_erase.mp hx
        rcases mem_insert.mp (hsub hxA) with rfl | hxB
        · exact False.elim (hx_ne rfl)
        · exact hxB)
      (fun C hC => by
        have hsub := mem_powerset.mp hC
        refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, mem_insert_self p C⟩
        rcases mem_insert.mp hx with hxp | hxC
        · rw [hxp]; exact mem_insert_self p B
        · exact mem_insert_of_mem (hsub hxC))
      (fun A hA => insert_erase (mem_filter.mp hA).2)
      (fun C hC => erase_insert (fun hpC => hp_not ((mem_powerset.mp hC) hpC)))
      (fun A hA => by
        have hpA : p ∈ A := (mem_filter.mp hA).2
        have hcard : A.card = (A.erase p).card + 1 := by
          have _hpos : 0 < A.card := card_pos.mpr ⟨p, hpA⟩
          rw [card_erase_of_mem hpA]; omega
        have hpr : ∏ q ∈ A, q = p * ∏ q ∈ A.erase p, q :=
          (Finset.mul_prod_erase A (fun q => q) hpA).symm
        rw [hpr, hcard, pow_add, pow_one]
        split_ifs <;> ring)
  have hout : ((insert p B).powerset).filter (fun A => ¬ p ∈ A) = B.powerset := by
    ext A
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hsub, hnp⟩ x hx
      rcases mem_insert.mp (hsub hx) with rfl | hxB
      · exact False.elim (hnp hx)
      · exact hxB
    · intro hsub
      exact ⟨fun x hx => mem_insert_of_mem (hsub hx), fun hpA => hp_not (hsub hpA)⟩
  rw [hin, hout, sum_sub_distrib]
  ring

/-- **Exact semiprime evaluation (`p₁ < p₂`, `p₁ ≤ D < p₁ * p₂`):**
`vaughanLowTypeI D (p₁ * p₂) = -log(p₁ * p₂)` when `p₂ ≤ D` (balanced semiprime) and `0` when
`p₂ > D` (mixed semiprime). -/
theorem vaughanLowTypeI_semiprime_eq {D p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hlt : p₁ < p₂)
    (hp₁D : p₁ ≤ D) (hprodD : D < p₁ * p₂) :
    vaughanLowTypeI D (p₁ * p₂) =
      if p₂ ≤ D then -Real.log (((p₁ * p₂ : ℕ) : ℝ)) else 0 := by
  have hn2 : 2 ≤ p₁ * p₂ := by nlinarith [hp₁.two_le, hp₂.two_le]
  rw [(vaughanLowTypeI_apply_of_two_le D hn2).1]
  let T : Finset ℕ := insert p₁ {p₂}
  have hp1_not : p₁ ∉ ({p₂} : Finset ℕ) := by simp [hlt.ne]
  have hprod_T : ∏ p ∈ T, p = p₁ * p₂ := by
    dsimp only [T]
    rw [prod_insert hp1_not, prod_singleton]
  have hT_pr : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp'
    · exact hp₁
    · rw [mem_singleton.mp hp']; exact hp₂
  rw [← hprod_T, sum_divisors_le_moebius_prod_primes hT_pr D]
  dsimp only [T]
  rw [sum_moebius_le_insert_notMem hp1_not D,
    show ({p₂} : Finset ℕ) = insert p₂ ∅ by rfl,
    powerset_insert, powerset_empty]
  have hins_disj : ({∅} : Finset (Finset ℕ)) ∩ (({∅} : Finset (Finset ℕ)).image (insert p₂)) = ∅ := by
    simp
  rw [sum_union (disjoint_iff_inter_eq_empty.mpr hins_disj), sum_image (by simp),
    sum_singleton, sum_singleton]
  simp only [prod_empty, card_empty, pow_zero, mul_one,
    insert_empty_eq, prod_singleton, card_singleton, pow_one]
  have h1D : 1 ≤ D := le_trans hp₁.one_lt.le hp₁D
  rw [if_pos h1D, if_pos hp₁D, if_neg (not_le_of_gt hprodD), hprod_T]
  by_cases hp₂D : p₂ ≤ D
  · rw [if_pos hp₂D, if_pos hp₂D]; ring
  · rw [if_neg hp₂D, if_neg hp₂D]; ring

/-- **Unconditional 3-prime composite nonpositivity on `(N, 2 N]` (`N ≥ 9`, `D = ⌊√(2 N)⌋`):**
for all primes `p₁ < p₂ < p₃` with `p₁ * p₂ * p₃ ∈ Ioc N (2 * N)`,
`vaughanLowTypeI (Nat.sqrt (2 * N)) (p₁ * p₂ * p₃) ≤ 0`. -/
theorem vaughanLowTypeI_three_primes_nonpos {N p₁ p₂ p₃ : ℕ}
    (hN : 9 ≤ N) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hn : p₁ * p₂ * p₃ ∈ Ioc N (2 * N)) :
    vaughanLowTypeI (Nat.sqrt (2 * N)) (p₁ * p₂ * p₃) ≤ 0 := by
  obtain ⟨hN_lt, hn_le2N⟩ := mem_Ioc.mp hn
  let D : ℕ := Nat.sqrt (2 * N)
  have hn2 : 2 ≤ p₁ * p₂ * p₃ := by omega
  rw [(vaughanLowTypeI_apply_of_two_le D hn2).1]
  have hlog_nn : 0 ≤ Real.log (((p₁ * p₂ * p₃ : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p₁ * p₂ * p₃))
  refine mul_nonpos_of_nonneg_of_nonpos hlog_nn ?_
  have hp₁_le_D : p₁ ≤ D := by
    refine Nat.le_sqrt.mpr ?_
    have h1 : p₁ * p₁ ≤ p₁ * p₂ * p₃ := by
      calc
        p₁ * p₁ ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ h12.le
        _ ≤ (p₁ * p₂) * p₃ := Nat.le_mul_of_pos_right _ hp₃.pos
    exact h1.trans hn_le2N
  have hD_lt_23 : D < p₂ * p₃ := by
    by_contra hnot
    have hle : p₂ * p₃ ≤ D := not_lt.mp hnot
    have hD2 : D * D ≤ 2 * N := Nat.sqrt_le (2 * N)
    have hD6 : (D * D) * (D * D) * (D * D) ≤ (2 * N) * (2 * N) * (2 * N) :=
      Nat.mul_le_mul (Nat.mul_le_mul hD2 hD2) hD2
    let n : ℕ := p₁ * p₂ * p₃
    have hn_sq_le : n * n ≤ (p₂ * p₃) * (p₂ * p₃) * (p₂ * p₃) := by
      have ha : p₁ * p₂ ≤ p₂ * p₃ := by nlinarith
      have hb : p₁ * p₃ ≤ p₂ * p₃ := Nat.mul_le_mul_right p₃ h12.le
      calc
        n * n = (p₁ * p₂) * (p₁ * p₃) * (p₂ * p₃) := by dsimp only [n]; ring
        _ ≤ (p₂ * p₃) * (p₂ * p₃) * (p₂ * p₃) :=
          Nat.mul_le_mul_right (p₂ * p₃) (Nat.mul_le_mul ha hb)
    have h23_3_le : (p₂ * p₃) * (p₂ * p₃) * (p₂ * p₃) ≤ D * D * D :=
      Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
    have hn2_le_D3 : n * n ≤ D * D * D := hn_sq_le.trans h23_3_le
    have hn4_le_D6 : (n * n) * (n * n) ≤ (D * D) * (D * D) * (D * D) := by
      calc
        (n * n) * (n * n) ≤ (D * D * D) * (D * D * D) := Nat.mul_le_mul hn2_le_D3 hn2_le_D3
        _ = (D * D) * (D * D) * (D * D) := by ring
    have h8N3_lt_n4 : (2 * N) * (2 * N) * (2 * N) < (n * n) * (n * n) := by
      have hNN_pos : 0 < N * N := by nlinarith [hN]
      have h8 : (2 * N) * (2 * N) * (2 * N) < (N * N) * (N * N) := by
        calc
          (2 * N) * (2 * N) * (2 * N) = (8 * N) * (N * N) := by ring
          _ < (N * N) * (N * N) := (Nat.mul_lt_mul_right hNN_pos).mpr (by nlinarith [hN])
      have hN2 : N * N < n * n := by nlinarith [hN, hN_lt]
      have hN4 : (N * N) * (N * N) < (n * n) * (n * n) := by nlinarith [hN2]
      exact lt_trans h8 hN4
    omega
  have hD_lt_123 : D < p₁ * (p₂ * p₃) := by nlinarith [hp₁.two_le]
  let B : Finset ℕ := insert p₂ {p₃}
  let T : Finset ℕ := insert p₁ B
  have hp2_not : p₂ ∉ ({p₃} : Finset ℕ) := by simp [h23.ne]
  have hp1_not : p₁ ∉ B := by
    simp only [B, mem_insert, mem_singleton, not_or]
    exact ⟨h12.ne, (lt_trans h12 h23).ne⟩
  have hprod_T : ∏ p ∈ T, p = p₁ * p₂ * p₃ := by
    dsimp only [T, B]
    rw [prod_insert hp1_not, prod_insert hp2_not, prod_singleton, mul_assoc]
  have hT_pr : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hpB
    · exact hp₁
    · rcases mem_insert.mp hpB with rfl | hp'
      · exact hp₂
      · rw [mem_singleton.mp hp']; exact hp₃
  rw [← hprod_T, sum_divisors_le_moebius_prod_primes hT_pr D]
  dsimp only [T]
  rw [sum_moebius_le_insert_notMem hp1_not D]
  refine Finset.sum_nonpos fun C hC => ?_
  have hC_cases : C = ∅ ∨ C = {p₂} ∨ C = {p₃} ∨ C = {p₂, p₃} := by
    have hsub : C ⊆ insert p₂ {p₃} := mem_powerset.mp hC
    by_cases h2 : p₂ ∈ C <;> by_cases h3 : p₃ ∈ C
    · right; right; right
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; simpa only [mem_insert, mem_singleton] using hsub hx
      · rintro (rfl | rfl); exact h2; exact h3
    · right; left
      ext x; simp only [mem_singleton]
      constructor
      · intro hx
        rcases mem_insert.mp (hsub hx) with rfl | hx3
        · rfl
        · exact False.elim (h3 (mem_singleton.mp hx3 ▸ hx))
      · rintro rfl; exact h2
    · right; right; left
      ext x; simp only [mem_singleton]
      constructor
      · intro hx
        rcases mem_insert.mp (hsub hx) with rfl | hx3
        · exact False.elim (h2 hx)
        · exact mem_singleton.mp hx3
      · rintro rfl; exact h3
    · left
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      rcases mem_insert.mp (hsub hx) with rfl | hx3
      · exact h2 hx
      · exact h3 (mem_singleton.mp hx3 ▸ hx)
  rcases hC_cases with rfl | rfl | rfl | heq23
  · simp only [prod_empty, card_empty, pow_zero, mul_one]
    have h1D : 1 ≤ D := le_trans hp₁.one_lt.le hp₁_le_D
    rw [if_pos h1D, if_pos hp₁_le_D, sub_self]
  · simp only [prod_singleton, card_singleton, pow_one]
    by_cases h12D : p₁ * p₂ ≤ D
    · have hp₂D : p₂ ≤ D := (Nat.le_mul_of_pos_left p₂ hp₁.pos).trans h12D
      rw [if_pos hp₂D, if_pos h12D, sub_self]
    · rw [if_neg h12D, sub_zero]
      split_ifs <;> norm_num
  · simp only [prod_singleton, card_singleton, pow_one]
    by_cases h13D : p₁ * p₃ ≤ D
    · have hp₃D : p₃ ≤ D := (Nat.le_mul_of_pos_left p₃ hp₁.pos).trans h13D
      rw [if_pos hp₃D, if_pos h13D, sub_self]
    · rw [if_neg h13D, sub_zero]
      split_ifs <;> norm_num
  · rw [heq23]
    have hpr : ∏ q ∈ ({p₂, p₃} : Finset ℕ), q = p₂ * p₃ := prod_pair h23.ne
    have hcd : ({p₂, p₃} : Finset ℕ).card = 2 := card_pair h23.ne
    rw [hpr, hcd, if_neg (not_le_of_gt hD_lt_23), if_neg (not_le_of_gt hD_lt_123), sub_self]

/-- **Sharp `Ω(n) = 4` quartic-prime `+3 log n` spoofing law (`p₁ < p₂ < p₃ < p₄`,
`p₃ * p₄ ≤ D < p₁ * p₂ * p₃`):**
all `11` subsets of `{p₁, p₂, p₃, p₄}` of size `≤ 2` lie `≤ D` while all `5` subsets of size `≥ 3`
lie `> D`, evaluating `vaughanLowTypeI D (p₁ * p₂ * p₃ * p₄) = 3 * log(p₁ * p₂ * p₃ * p₄) > 0`. -/
theorem vaughanLowTypeI_four_primes_eq_three_log {D p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (hpair_le : p₃ * p₄ ≤ D) (htriple_gt : D < p₁ * p₂ * p₃) :
    vaughanLowTypeI D (p₁ * p₂ * p₃ * p₄) =
      3 * Real.log (((p₁ * p₂ * p₃ * p₄ : ℕ) : ℝ)) ∧
    0 < vaughanLowTypeI D (p₁ * p₂ * p₃ * p₄) := by
  have hn2 : 2 ≤ p₁ * p₂ * p₃ * p₄ := by
    have h1 : 2 ≤ p₁ * p₂ := by nlinarith [hp₁.two_le, hp₂.two_le]
    have h2 : 2 ≤ p₃ * p₄ := by nlinarith [hp₃.two_le, hp₄.two_le]
    nlinarith
  have hval :
      vaughanLowTypeI D (p₁ * p₂ * p₃ * p₄) =
        3 * Real.log (((p₁ * p₂ * p₃ * p₄ : ℕ) : ℝ)) := by
    rw [(vaughanLowTypeI_apply_of_two_le D hn2).1]
    let B : Finset ℕ := insert p₂ (insert p₃ {p₄})
    let T : Finset ℕ := insert p₁ B
    have hp3_not : p₃ ∉ ({p₄} : Finset ℕ) := by simp [h34.ne]
    have hp2_not : p₂ ∉ (insert p₃ ({p₄} : Finset ℕ)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨h23.ne, (lt_trans h23 h34).ne⟩
    have hp1_not : p₁ ∉ B := by
      simp only [B, mem_insert, mem_singleton, not_or]
      exact ⟨h12.ne, (lt_trans h12 h23).ne, (lt_trans (lt_trans h12 h23) h34).ne⟩
    have hprod_T : ∏ p ∈ T, p = p₁ * p₂ * p₃ * p₄ := by
      dsimp only [T, B]
      rw [prod_insert hp1_not, prod_insert hp2_not, prod_insert hp3_not, prod_singleton]
      ring
    have hT_pr : ∀ p ∈ T, p.Prime := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hpB
      · exact hp₁
      · rcases mem_insert.mp hpB with rfl | hp34
        · exact hp₂
        · rcases mem_insert.mp hp34 with rfl | hp4
          · exact hp₃
          · rw [mem_singleton.mp hp4]; exact hp₄
    rw [← hprod_T, sum_divisors_le_moebius_prod_primes hT_pr D]
    dsimp only [T]
    rw [sum_moebius_le_insert_notMem hp1_not D]
    -- Expand the sum over `B.powerset` (`B = insert p₂ (insert p₃ {p₄})`, 8 subsets) recursively.
    let g : Finset ℕ → ℝ := fun C =>
      (if (∏ q ∈ C, q) ≤ D then (-1 : ℝ) ^ C.card else 0) -
        (if p₁ * (∏ q ∈ C, q) ≤ D then (-1 : ℝ) ^ C.card else 0)
    have hexpand : ∀ {x : ℕ} {S : Finset ℕ}, x ∉ S → ∀ f : Finset ℕ → ℝ,
        ∑ C ∈ (insert x S).powerset, f C =
          (∑ E ∈ S.powerset, f E) + (∑ E ∈ S.powerset, f (insert x E)) := by
      intro x S hx f
      rw [← Finset.sum_filter_add_sum_filter_not (insert x S).powerset (fun C => x ∈ C) f,
        add_comm]
      congr 1
      · congr 1; ext C; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨hsub, hnx⟩ y hy
          rcases mem_insert.mp (hsub hy) with rfl | hyS
          · exact False.elim (hnx hy)
          · exact hyS
        · intro hsub
          exact ⟨fun y hy => mem_insert_of_mem (hsub hy), fun hxC => hx (hsub hxC)⟩
      · refine Finset.sum_bij'
          (fun C _ => C.erase x)
          (fun E _ => insert x E)
          (fun C hC => by
            have hsub := mem_powerset.mp (mem_filter.mp hC).1
            refine mem_powerset.mpr fun y hy => ?_
            obtain ⟨hy_ne, hyC⟩ := mem_erase.mp hy
            rcases mem_insert.mp (hsub hyC) with rfl | hyS
            · exact False.elim (hy_ne rfl)
            · exact hyS)
          (fun E hE => by
            have hsub := mem_powerset.mp hE
            refine mem_filter.mpr ⟨mem_powerset.mpr fun y hy => ?_, mem_insert_self x E⟩
            rcases mem_insert.mp hy with hyx | hyE
            · rw [hyx]; exact mem_insert_self x S
            · exact mem_insert_of_mem (hsub hyE))
          (fun C hC => insert_erase (mem_filter.mp hC).2)
          (fun E hE => erase_insert (fun hxE => hx ((mem_powerset.mp hE) hxE)))
          (fun C hC => by rw [insert_erase (mem_filter.mp hC).2])
    change Real.log (((∏ p ∈ insert p₁ B, p : ℕ) : ℝ)) * (∑ C ∈ B.powerset, g C) = _
    rw [hprod_T]
    dsimp only [B]
    have hp4_not : p₄ ∉ (∅ : Finset ℕ) := notMem_empty p₄
    rw [show ({p₄} : Finset ℕ) = insert p₄ ∅ by rfl] at hp3_not hp2_not ⊢
    rw [hexpand hp2_not g,
      hexpand hp3_not g,
      hexpand hp3_not (fun E => g (insert p₂ E)),
      hexpand hp4_not g,
      hexpand hp4_not (fun E => g (insert p₃ E)),
      hexpand hp4_not (fun E => g (insert p₂ E)),
      hexpand hp4_not (fun E => g (insert p₂ (insert p₃ E))),
      powerset_empty]
    simp only [sum_singleton, g]
    -- Simplify all 8 subset products and cardinalities.
    have hp2_n3 : p₂ ∉ insert p₃ (∅ : Finset ℕ) := by simp [h23.ne]
    have hp2_n4 : p₂ ∉ insert p₄ (∅ : Finset ℕ) := by simp [(lt_trans h23 h34).ne]
    have hp3_n4 : p₃ ∉ insert p₄ (∅ : Finset ℕ) := by simp [h34.ne]
    have hp2_n34 : p₂ ∉ insert p₃ (insert p₄ (∅ : Finset ℕ)) := by
      simp [h23.ne, (lt_trans h23 h34).ne]
    simp only [prod_insert hp4_not, prod_insert hp3_n4, prod_insert hp2_n3, prod_insert hp2_n4,
      prod_insert hp2_n34, prod_insert (notMem_empty p₃), prod_insert (notMem_empty p₂),
      prod_empty, mul_one,
      card_insert_of_notMem hp4_not, card_insert_of_notMem hp3_n4,
      card_insert_of_notMem hp2_n3, card_insert_of_notMem hp2_n4,
      card_insert_of_notMem hp2_n34, card_insert_of_notMem (notMem_empty p₃),
      card_insert_of_notMem (notMem_empty p₂), card_empty]
    -- All products of size `≤ 2` are `≤ p₃ * p₄ ≤ D`; all products of size `≥ 3` are `≥ p₁ * p₂ * p₃ > D`.
    have h_1 : 1 ≤ D := by nlinarith [hp₃.two_le, hp₄.two_le]
    have h_p1 : p₁ ≤ D := by nlinarith [hp₄.two_le]
    have h_p4 : p₄ ≤ D := by nlinarith [hp₃.two_le]
    have h_14 : p₁ * p₄ ≤ D := (Nat.mul_le_mul_right p₄ (lt_trans h12 h23).le).trans hpair_le
    have h_p3 : p₃ ≤ D := by nlinarith [hp₄.two_le]
    have h_13 : p₁ * p₃ ≤ D :=
      (Nat.mul_le_mul (lt_trans h12 h23).le h34.le).trans hpair_le
    have h_34 : p₃ * p₄ ≤ D := hpair_le
    have h_134 : ¬ p₁ * (p₃ * p₄) ≤ D := not_le_of_gt (lt_of_lt_of_le htriple_gt
      (by rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left p₁ h23.le) h34.le))
    have h_p2 : p₂ ≤ D := by nlinarith [hp₄.two_le]
    have h_12 : p₁ * p₂ ≤ D :=
      (Nat.mul_le_mul (lt_trans h12 h23).le (lt_trans h23 h34).le).trans hpair_le
    have h_24 : p₂ * p₄ ≤ D := (Nat.mul_le_mul_right p₄ h23.le).trans hpair_le
    have h_124 : ¬ p₁ * (p₂ * p₄) ≤ D := not_le_of_gt (lt_of_lt_of_le htriple_gt
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_left (p₁ * p₂) h34.le))
    have h_23 : p₂ * p₃ ≤ D := (Nat.mul_le_mul h23.le h34.le).trans hpair_le
    have h_123 : ¬ p₁ * (p₂ * p₃) ≤ D :=
      not_le_of_gt (by rwa [← mul_assoc])
    have h_234 : ¬ p₂ * (p₃ * p₄) ≤ D := not_le_of_gt (lt_of_lt_of_le htriple_gt
      ((Nat.mul_le_mul (Nat.mul_le_mul h12.le h23.le) h34.le).trans_eq (mul_assoc p₂ p₃ p₄)))
    have h_1234 : ¬ p₁ * (p₂ * (p₃ * p₄)) ≤ D := not_le_of_gt (lt_of_lt_of_le htriple_gt
      (by
        have h1 : p₁ * p₂ * p₃ * 1 ≤ p₁ * p₂ * p₃ * p₄ :=
          Nat.mul_le_mul_left (p₁ * p₂ * p₃) hp₄.pos
        linarith [show p₁ * p₂ * p₃ * p₄ = p₁ * (p₂ * (p₃ * p₄)) by ring, h1]))
    rw [if_pos h_1, if_pos h_p1, if_pos h_p4, if_pos h_14,
      if_pos h_p3, if_pos h_13, if_pos h_34, if_neg h_134,
      if_pos h_p2, if_pos h_12, if_pos h_24, if_neg h_124,
      if_pos h_23, if_neg h_123, if_neg h_234, if_neg h_1234]
    norm_num
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hlog_pos : 0 < Real.log (((p₁ * p₂ * p₃ * p₄ : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p₁ * p₂ * p₃ * p₄))
  linarith

/-- **Explicit dyadic octave quartic-prime spoofer (`N = 96576`, `n = 13 · 17 · 19 · 23 = 96577`):**
at `N = 96576` (`D = ⌊√(2 N)⌋ = 439`), the composite `n = 96577 ∈ (N, 2 N]` satisfies
`vaughanLowTypeI (Nat.sqrt (2 * N)) n = 3 * log n > 0 = Λ(n)`. -/
theorem exists_dyadic_quartic_vaughanLowTypeI_spoofer :
    ∃ N : ℕ, 9 ≤ N ∧
      ∃ n ∈ Ioc N (2 * N),
        ¬ n.Prime ∧
        vaughanLowTypeI (Nat.sqrt (2 * N)) n = 3 * Real.log (n : ℝ) ∧
        0 < vaughanLowTypeI (Nat.sqrt (2 * N)) n := by
  refine ⟨96576, by omega, 13 * 17 * 19 * 23, mem_Ioc.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · have hD : Nat.sqrt (2 * 96576) = 439 :=
      Nat.le_antisymm
        (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
        (Nat.le_sqrt.mpr (by norm_num))
    rw [hD]
    exact vaughanLowTypeI_four_primes_eq_three_log
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

#print axioms derivAF_mul
#print axioms moebius_mul_vonMangoldt_eq_neg_derivAF
#print axioms truncAF_truncMoebius_mul_truncVonMangoldt
#print axioms vaughanLowTypeI_eq_derivAF
#print axioms vaughanLowTypeI_apply_of_two_le
#print axioms typeIILong_mul_typeIIShort_apply_eq_zero_of_lt
#print axioms vonMangoldt_eq_vaughanLowTypeI_sub_supraSqrtHyperbola
#print axioms goldbach_supraSqrtHyperbola_cofactor_switch_eq
#print axioms vaughanLowTypeI_prime_eq
#print axioms vaughanLowTypeI_prime_pow_eq_zero
#print axioms vaughanLowTypeI_semiprime_eq
#print axioms vaughanLowTypeI_three_primes_nonpos
#print axioms vaughanLowTypeI_four_primes_eq_three_log
#print axioms exists_dyadic_quartic_vaughanLowTypeI_spoofer

end
end GaloisForLFunctions.Goldbach.Parity
