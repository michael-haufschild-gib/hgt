import GaloisForLFunctions.RHTower.Sieve.VaughanTypeIIEstimate

/-!
# Universal Two-Function Vaughan Identity, Sub-`√(N / 8)` Support Rigidity, and the Spoof-Free Odd-Order Brun–Vaughan Prime Minorant Ladder

Can replacing truncated Möbius `G = μ_{≤ D}` in Vaughan's identity at `F = Λ_{≤ ⌊√(2 N)⌋}` by an
auxiliary weight `G` supported on a shorter divisor horizon `[1, R]` (`8 R² ≤ N`, so the triple
convolution `ζ * Λ_{≤ D} * G` has sub-level-`N` Type-I modulus `D R ≤ N / 2`) produce a
composite-nonpositive Type-I prime minorant `W_{D, G}(n) = (log * G)(n) - (ζ * Λ_{≤ D} * G)(n)` on
`(N, 2 N]`?

This module proves that sub-`√(N / 8)` support forces identical mixed-semiprime prime-spoofing
`W_{D, G}(p₁ q) = W_{D, G}(q)`, while at full square-root support `D = ⌊√M⌋` combining Vaughan's
identity with odd-order Brun prime-factor multiplicity truncation eliminates **both** level-`N`
odd-prime-product spoofing and quartic-prime `+3 log n` spoofing across all orders `2 r + 1`:

1. **Universal two-function Vaughan identity & sub-`√(N / 8)` support obstruction
   (`generalized_vaughan_identity`, `vonMangoldt_eq_generalizedVaughanTypeI_add_rem`,
   `generalizedVaughanTypeI_prime_eq`,
   `generalizedVaughanTypeI_mixedSemiprime_eq_prime_of_gt_support`,
   `generalizedVaughanTypeI_prime_nonpos_of_composite_nonpos`):**
   - For arbitrary `F, G : ArithmeticFunction ℝ`, `Λ = F + log * G - ζ * F * G + (Λ - F) * (1 - ζ * G)`.
   - Whenever `G(d) = 0` for `d > R` (`R ≤ D`), `W_{D, G}(q) = G(1) log q` on every prime `q > D`
     and `W_{D, G}(p₁ q) = G(1) log q` on every mixed semiprime `p₁ q` with primes `R < p₁ ≤ D < q`.
   - When `1 ≤ R` and `8 R² ≤ N`, Bertrand primes `p₁ ∈ (R, 2 R]` and `q > ⌊√(2 N)⌋` yield a
     composite `p₁ q ∈ (N, 2 N]`, forcing `G(1) ≤ 0` and `W_{⌊√(2 N)⌋, G}(q) ≤ 0` on all primes
     `q ∈ (N, 2 N]` whenever `W_{⌊√(2 N)⌋, G} ≤ 0` on composites in `(N, 2 N]`.

2. **Square-root Vaughan minorant criterion & spoof-free odd-order Brun–Vaughan ladder
   (`generalizedVaughanTypeI_le_vonMangoldt_of_zeta_mul_nonpos`,
   `oddBrunMoebiusAF`, `oddBrunVaughanMinorant`,
   `zeta_mul_oddBrunMoebiusAF_nonpos`,
   `oddBrunVaughanMinorant_le_vonMangoldt`,
   `oddBrunVaughanMinorant_prime_eq`,
   `oddBrunVaughanMinorant_eq_vonMangoldt_of_pow_gt`):**
   - At `D = ⌊√M⌋`, any `G` with `G(1) = 1` and `(ζ * G)(b) ≤ 0` for `2 ≤ b ≤ D` satisfies
     `W_{D, G}(n) ≤ Λ(n)` across all `n ∈ (D, M]`.
   - Setting `oddBrunMoebiusAF D r d = μ(d)` when `d ≤ D ∧ ω(d) ≤ 2 r + 1` (and `0` otherwise)
     evaluates `(ζ * G_{D, r})(b)` exclusively on `2 ≤ b ≤ D` — where `d ∣ b → d ≤ D` holds
     automatically — yielding `(ζ * G_{D, r})(b) ≤ 0`, `oddBrunVaughanMinorant D r n ≤ Λ(n)` for
     every `r : ℕ` and `n ∈ (D, M]`, `= log q` on every prime `q ∈ (D, M]`, and `= Λ(n)`
     identically whenever `D < 2^(2 r + 2)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Universal Two-Function Vaughan Identity & Sub-`√(N / 8)` Support Obstruction -/

/-- **Universal two-function Vaughan ring identity:**
for arbitrary `F, G : ArithmeticFunction ℝ`,
`Λ = F + log * G - ζ * F * G + (Λ - F) * (1 - ζ * G)`. -/
theorem generalized_vaughan_identity (F G : ArithmeticFunction ℝ) :
    (vonMangoldt : ArithmeticFunction ℝ) =
      F + ArithmeticFunction.log * G - (zeta : ArithmeticFunction ℝ) * F * G +
        (vonMangoldt - F) * ((1 : ArithmeticFunction ℝ) - (zeta : ArithmeticFunction ℝ) * G) := by
  have hkey : (vonMangoldt : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) =
      ArithmeticFunction.log := vonMangoldt_mul_zeta
  linear_combination G * hkey

/-- Generalized Type-I functional `W_{D, G} = log * G - ζ * Λ_{≤ D} * G`. -/
def generalizedVaughanTypeI (D : ℕ) (G : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.log * G -
    (zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF vonMangoldt D * G

/-- Above `D`, `Λ(n)` splits into `generalizedVaughanTypeI D G n` plus the generalized Type-II
remainder `((Λ - Λ_{≤ D}) * (1 - ζ * G))(n)`. -/
theorem vonMangoldt_eq_generalizedVaughanTypeI_add_rem {D n : ℕ} (hDn : D < n)
    (G : ArithmeticFunction ℝ) :
    (vonMangoldt : ArithmeticFunction ℝ) n =
      generalizedVaughanTypeI D G n +
        ((vonMangoldt - RHTower.Sieve.truncAF vonMangoldt D) *
          ((1 : ArithmeticFunction ℝ) - (zeta : ArithmeticFunction ℝ) * G)) n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (generalized_vaughan_identity (RHTower.Sieve.truncAF vonMangoldt D) G)
  have h0 : RHTower.Sieve.truncAF vonMangoldt D n = 0 :=
    RHTower.Sieve.truncAF_apply_of_gt hDn
  change (vonMangoldt : ArithmeticFunction ℝ) n =
    RHTower.Sieve.truncAF vonMangoldt D n + (ArithmeticFunction.log * G) n -
      ((zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF vonMangoldt D * G) n +
      ((vonMangoldt - RHTower.Sieve.truncAF vonMangoldt D) *
        ((1 : ArithmeticFunction ℝ) - (zeta : ArithmeticFunction ℝ) * G)) n at h
  have hdef : generalizedVaughanTypeI D G n =
      (ArithmeticFunction.log * G) n -
        ((zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF vonMangoldt D * G) n := rfl
  linarith [h, h0, hdef]

private lemma mul_apply_of_divisors_gt_zero {f G : ArithmeticFunction ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hzero : ∀ d ∈ n.divisors, d ≠ 1 → G d = 0) :
    (f * G) n = f n * G 1 := by
  rw [ArithmeticFunction.mul_apply]
  have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, by omega⟩
  rw [← Finset.sum_erase_add n.divisorsAntidiagonal _ hmem]
  have her : ∑ ab ∈ n.divisorsAntidiagonal.erase (n, 1), f ab.1 * G ab.2 = 0 := by
    refine sum_eq_zero fun ab hab => ?_
    obtain ⟨hne, hanti⟩ := mem_erase.mp hab
    obtain ⟨hprod, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
    have hd_mem : ab.2 ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨⟨ab.1, by rw [mul_comm]; exact hprod.symm⟩, hne0⟩
    have hd_ne1 : ab.2 ≠ 1 := by
      intro h1
      have ha : ab.1 = n := by rw [h1, mul_one] at hprod; exact hprod
      exact hne (Prod.ext ha h1)
    rw [hzero ab.2 hd_mem hd_ne1, mul_zero]
  rw [her, zero_add]

/-- **Prime evaluation of `generalizedVaughanTypeI D G` (`max R D < q`):**
if `G(d) = 0` for all `d > R`, then `generalizedVaughanTypeI D G q = G 1 * log q` on every prime
`q > max R D`. -/
theorem generalizedVaughanTypeI_prime_eq {R D q : ℕ} {G : ArithmeticFunction ℝ}
    (hsupp : ∀ d : ℕ, R < d → G d = 0) (hq : q.Prime) (hRq : R < q) (hDq : D < q) :
    generalizedVaughanTypeI D G q = G 1 * Real.log (q : ℝ) := by
  have hdiv0 : ∀ d ∈ q.divisors, d ≠ 1 → G d = 0 := by
    intro d hd hne1
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · exact False.elim (hne1 rfl)
    · exact hsupp q hRq
  change (ArithmeticFunction.log * G) q -
      (((zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF vonMangoldt D) * G) q = _
  rw [mul_apply_of_divisors_gt_zero hq.pos hdiv0,
    mul_apply_of_divisors_gt_zero hq.pos hdiv0,
    ArithmeticFunction.log_apply, coe_zeta_mul_apply]
  have hsum0 : ∑ e ∈ q.divisors, RHTower.Sieve.truncAF vonMangoldt D e = 0 := by
    refine sum_eq_zero fun e he => ?_
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp he
    rcases hq.eq_one_or_self_of_dvd e hdvd with rfl | rfl
    · rw [RHTower.Sieve.truncAF_apply]
      split_ifs <;> simp
    · exact RHTower.Sieve.truncAF_apply_of_gt hDq
  rw [hsum0, zero_mul, sub_zero, mul_comm]

/-- **Mixed-semiprime prime-value coincidence (`R < p₁ ≤ D < q`):**
when `G(d) = 0` for all `d > R`, every mixed semiprime `p₁ * q` (`R < p₁ ≤ D < q`) satisfies
`generalizedVaughanTypeI D G (p₁ * q) = G 1 * log q = generalizedVaughanTypeI D G q`. -/
theorem generalizedVaughanTypeI_mixedSemiprime_eq_prime_of_gt_support
    {R D p₁ q : ℕ} {G : ArithmeticFunction ℝ}
    (hsupp : ∀ d : ℕ, R < d → G d = 0)
    (hp₁ : p₁.Prime) (hq : q.Prime)
    (hRp₁ : R < p₁) (hp₁D : p₁ ≤ D) (hDq : D < q) :
    generalizedVaughanTypeI D G (p₁ * q) = G 1 * Real.log (q : ℝ) ∧
    generalizedVaughanTypeI D G (p₁ * q) = generalizedVaughanTypeI D G q := by
  have hp₁_lt_q : p₁ < q := lt_of_le_of_lt hp₁D hDq
  have hRq : R < q := lt_trans hRp₁ hp₁_lt_q
  have hpq_pos : 1 ≤ p₁ * q := Nat.mul_pos hp₁.pos hq.pos
  have hdiv0 : ∀ d ∈ (p₁ * q).divisors, d ≠ 1 → G d = 0 := by
    intro d hd hne1
    obtain ⟨hdvd, hne0⟩ := Nat.mem_divisors.mp hd
    have hd_ne0 : d ≠ 0 := fun h0 => hne0 (by rw [h0] at hdvd; exact zero_dvd_iff.mp hdvd)
    have hm_pr : d.minFac.Prime := Nat.minFac_prime hne1
    have hm_le : d.minFac ≤ d := Nat.minFac_le (Nat.pos_of_ne_zero hd_ne0)
    have hm_dvd : d.minFac ∣ p₁ * q := (Nat.minFac_dvd d).trans hdvd
    rcases hm_pr.dvd_mul.mp hm_dvd with h1 | h2
    · have heq := (Nat.prime_dvd_prime_iff_eq hm_pr hp₁).mp h1
      exact hsupp d (lt_of_lt_of_le (heq.symm ▸ hRp₁) hm_le)
    · have heq := (Nat.prime_dvd_prime_iff_eq hm_pr hq).mp h2
      exact hsupp d (lt_of_lt_of_le (heq.symm ▸ hRq) hm_le)
  have hval : generalizedVaughanTypeI D G (p₁ * q) = G 1 * Real.log (q : ℝ) := by
    change (ArithmeticFunction.log * G) (p₁ * q) -
        (((zeta : ArithmeticFunction ℝ) * RHTower.Sieve.truncAF vonMangoldt D) * G) (p₁ * q) = _
    rw [mul_apply_of_divisors_gt_zero hpq_pos hdiv0,
      mul_apply_of_divisors_gt_zero hpq_pos hdiv0,
      ArithmeticFunction.log_apply, coe_zeta_mul_apply]
    have hlog_pq :
        Real.log (((p₁ * q : ℕ) : ℝ)) = Real.log (p₁ : ℝ) + Real.log (q : ℝ) := by
      rw [Nat.cast_mul]
      exact Real.log_mul (Nat.cast_ne_zero.mpr hp₁.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)
    have hp₁_mem : p₁ ∈ (p₁ * q).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_right p₁ q, by omega⟩
    have hsum_e :
        ∑ e ∈ (p₁ * q).divisors, RHTower.Sieve.truncAF vonMangoldt D e =
          Real.log (p₁ : ℝ) := by
      rw [← Finset.sum_erase_add (p₁ * q).divisors _ hp₁_mem]
      have her0 :
          ∑ e ∈ ((p₁ * q).divisors).erase p₁, RHTower.Sieve.truncAF vonMangoldt D e = 0 := by
        refine sum_eq_zero fun e he => ?_
        obtain ⟨hne_p₁, he_div⟩ := mem_erase.mp he
        obtain ⟨he_dvd, _⟩ := Nat.mem_divisors.mp he_div
        by_cases he1 : e = 1
        · rw [he1, RHTower.Sieve.truncAF_apply]
          split_ifs <;> simp
        · have he_ne0 : e ≠ 0 := fun h0 => by
            rw [h0] at he_dvd
            have hpq0 := zero_dvd_iff.mp he_dvd
            omega
          -- Either `q ∣ e` (so `e ≥ q > D`) or `e` is coprime to `q`, forcing `e ∣ p₁` (`e = 1 ∨ p₁`).
          by_cases hqe : q ∣ e
          · have hqe_le : q ≤ e := Nat.le_of_dvd (Nat.pos_of_ne_zero he_ne0) hqe
            exact RHTower.Sieve.truncAF_apply_of_gt (lt_of_lt_of_le hDq hqe_le)
          · have hcop_eq : Nat.Coprime e q := (hq.coprime_iff_not_dvd.mpr hqe).symm
            have he_dvd_p₁ : e ∣ p₁ :=
              hcop_eq.dvd_of_dvd_mul_right (by rwa [mul_comm] at he_dvd)
            rcases hp₁.eq_one_or_self_of_dvd e he_dvd_p₁ with h1 | hp
            · exact False.elim (he1 h1)
            · exact False.elim (hne_p₁ hp)
      rw [her0, zero_add, RHTower.Sieve.truncAF_apply, if_pos hp₁D,
        ArithmeticFunction.vonMangoldt_apply_prime hp₁]
    rw [hlog_pq, hsum_e]
    ring
  exact ⟨hval, hval.trans (generalizedVaughanTypeI_prime_eq hsupp hq hRq hDq).symm⟩

/-- **Sub-`√(N / 8)` generalized Vaughan minorant no-go (`1 ≤ R`, `8 * R ^ 2 ≤ N`):**
if `G(d) = 0` for `d > R` and `generalizedVaughanTypeI ⌊√(2 N)⌋ G n ≤ 0` on all composites
`n ∈ Ioc N (2 * N)`, then `G 1 ≤ 0` and `generalizedVaughanTypeI ⌊√(2 N)⌋ G q ≤ 0` on every prime
`q ∈ Ioc N (2 * N)`. -/
theorem generalizedVaughanTypeI_prime_nonpos_of_composite_nonpos
    {N R : ℕ} {G : ArithmeticFunction ℝ}
    (hR : 1 ≤ R) (hRN : 8 * R ^ 2 ≤ N)
    (hsupp : ∀ d : ℕ, R < d → G d = 0)
    (hcomp : ∀ n ∈ Ioc N (2 * N), ¬ n.Prime →
      generalizedVaughanTypeI (Nat.sqrt (2 * N)) G n ≤ 0) :
    G 1 ≤ 0 ∧
      ∀ q ∈ Ioc N (2 * N), q.Prime →
        generalizedVaughanTypeI (Nat.sqrt (2 * N)) G q ≤ 0 := by
  let D : ℕ := Nat.sqrt (2 * N)
  obtain ⟨p₁, hp₁, hRp₁, hp₁_le2R⟩ := Nat.exists_prime_lt_and_le_two_mul R (by omega)
  have hp₁_sq_half : p₁ * p₁ ≤ N / 2 := by
    have h1 : p₁ * p₁ ≤ (2 * R) * (2 * R) := Nat.mul_le_mul hp₁_le2R hp₁_le2R
    omega
  have hD_sq : D * D ≤ 2 * N := Nat.sqrt_le (2 * N)
  have hDp₁_le_N : D * p₁ ≤ N := by
    have hsq : (D * p₁) * (D * p₁) ≤ N * N := by
      calc
        (D * p₁) * (D * p₁) = (p₁ * p₁) * (D * D) := by ring
        _ ≤ (N / 2) * (2 * N) := Nat.mul_le_mul hp₁_sq_half hD_sq
        _ = (2 * (N / 2)) * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
    nlinarith
  have hD_le_div : D ≤ N / p₁ := (Nat.le_div_iff_mul_le hp₁.pos).mpr hDp₁_le_N
  have _hD_pos : 0 < D := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨q₀, hq₀, hdiv_lt_q₀, hq₀_le2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N / p₁) (by omega)
  have hDq₀ : D < q₀ := lt_of_le_of_lt hD_le_div hdiv_lt_q₀
  have hp₁D : p₁ ≤ D :=
    (Nat.le_sqrt.mpr hp₁_sq_half).trans (Nat.sqrt_le_sqrt (by omega))
  have hN_lt_pq : N < p₁ * q₀ := by
    have hdm : p₁ * (N / p₁) + N % p₁ = N := Nat.div_add_mod N p₁
    have hmod : N % p₁ < p₁ := Nat.mod_lt N hp₁.pos
    calc
      N = p₁ * (N / p₁) + N % p₁ := hdm.symm
      _ < p₁ * (N / p₁) + p₁ := Nat.add_lt_add_left hmod _
      _ = p₁ * (N / p₁ + 1) := by ring
      _ ≤ p₁ * q₀ := Nat.mul_le_mul_left p₁ hdiv_lt_q₀
  have hpq_le_2N : p₁ * q₀ ≤ 2 * N := by
    have hmd : p₁ * (N / p₁) ≤ N := Nat.mul_div_le N p₁
    calc
      p₁ * q₀ ≤ p₁ * (2 * (N / p₁)) := Nat.mul_le_mul_left p₁ hq₀_le2
      _ = 2 * (p₁ * (N / p₁)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hmd
  have hnp : ¬ (p₁ * q₀).Prime := Nat.not_prime_mul hp₁.ne_one hq₀.ne_one
  have hle0 := hcomp (p₁ * q₀) (mem_Ioc.mpr ⟨hN_lt_pq, hpq_le_2N⟩) hnp
  have hcoinc :=
    (generalizedVaughanTypeI_mixedSemiprime_eq_prime_of_gt_support hsupp hp₁ hq₀ hRp₁ hp₁D hDq₀).1
  dsimp only [D] at hcoinc
  rw [hcoinc] at hle0
  have hlogq₀_pos : 0 < Real.log (q₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast hq₀.one_lt)
  have hG1_le0 : G 1 ≤ 0 := by
    by_contra hgt
    have hmul_pos : 0 < G 1 * Real.log (q₀ : ℝ) := mul_pos (lt_of_not_ge hgt) hlogq₀_pos
    linarith [hle0, hmul_pos]
  refine ⟨hG1_le0, fun q hq_mem hq_pr => ?_⟩
  have hNq : N < q := (mem_Ioc.mp hq_mem).1
  have hD_le_N : D ≤ N := by
    have hlt : 2 * N < (N + 1) * (N + 1) := by nlinarith [hR, hRN]
    exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hlt)
  have hDq : D < q := lt_of_le_of_lt hD_le_N hNq
  have hR_le_D : R ≤ D := le_trans hRp₁.le hp₁D
  have hRq : R < q := lt_of_le_of_lt hR_le_D hDq
  rw [generalizedVaughanTypeI_prime_eq hsupp hq_pr hRq hDq]
  exact mul_nonpos_of_nonpos_of_nonneg hG1_le0
    (Real.log_nonneg (by exact_mod_cast hq_pr.pos))

/-! ## §2. Square-Root Vaughan Minorant Criterion & Spoof-Free Odd-Order Brun–Vaughan Ladder -/

private lemma lt_succ_sqrt_sq_aux (M : ℕ) :
    M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := by
  by_contra hnot
  have hle : Nat.sqrt M + 1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
  omega

/-- **Square-root Vaughan prime minorant criterion (`⌊√M⌋ < n ≤ M`):**
any `G : ArithmeticFunction ℝ` with `G 1 = 1` and `(ζ * G)(b) ≤ 0` for all `2 ≤ b ≤ ⌊√M⌋`
satisfies `generalizedVaughanTypeI ⌊√M⌋ G n ≤ Λ(n)`. -/
theorem generalizedVaughanTypeI_le_vonMangoldt_of_zeta_mul_nonpos
    {M n : ℕ} (hDn : Nat.sqrt M < n) (hnM : n ≤ M)
    {G : ArithmeticFunction ℝ} (hG1 : G 1 = 1)
    (hnonpos : ∀ b ∈ Icc 2 (Nat.sqrt M), ((zeta : ArithmeticFunction ℝ) * G) b ≤ 0) :
    generalizedVaughanTypeI (Nat.sqrt M) G n ≤ (vonMangoldt : ArithmeticFunction ℝ) n := by
  let D : ℕ := Nat.sqrt M
  have hv := vonMangoldt_eq_generalizedVaughanTypeI_add_rem hDn G
  have hn_lt : n < (D + 1) * (D + 1) := lt_of_le_of_lt hnM (lt_succ_sqrt_sq_aux M)
  have hrem_nn :
      0 ≤ ((vonMangoldt - RHTower.Sieve.truncAF vonMangoldt D) *
        ((1 : ArithmeticFunction ℝ) - (zeta : ArithmeticFunction ℝ) * G)) n := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_nonneg fun ab hab => ?_
    obtain ⟨hprod, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    by_cases ha : ab.1 ≤ D
    · rw [RHTower.Sieve.vonMangoldt_sub_truncAF_eq_zero ha, zero_mul]
    · have ha_gt : D < ab.1 := lt_of_not_ge ha
      have hΛa :
          (vonMangoldt - RHTower.Sieve.truncAF vonMangoldt D) ab.1 = vonMangoldt ab.1 := by
        change vonMangoldt ab.1 - RHTower.Sieve.truncAF vonMangoldt D ab.1 = _
        rw [RHTower.Sieve.truncAF_apply_of_gt ha_gt, sub_zero]
      rw [hΛa]
      have hb_pos : 1 ≤ ab.2 :=
        Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hprod, h0, mul_zero])
      have hb_le : ab.2 ≤ D := by
        by_contra hb_gt
        have hsq : (D + 1) * (D + 1) ≤ ab.1 * ab.2 := Nat.mul_le_mul (by omega) (by omega)
        omega
      refine mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
      change 0 ≤ (1 : ArithmeticFunction ℝ) ab.2 - ((zeta : ArithmeticFunction ℝ) * G) ab.2
      by_cases hb1 : ab.2 = 1
      · rw [hb1, ArithmeticFunction.one_apply, if_pos rfl, coe_zeta_mul_apply,
          Nat.divisors_one, sum_singleton, hG1, sub_self]
      · rw [ArithmeticFunction.one_apply, if_neg hb1, zero_sub, neg_nonneg]
        exact hnonpos ab.2 (mem_Icc.mpr ⟨by omega, hb_le⟩)
  linarith [hv, hrem_nn]

/-- Level-`D` odd-order Brun-truncated Möbius function: `μ(d)` when `d ≤ D` and
`d.primeFactors.card ≤ 2 r + 1`, and `0` otherwise. -/
def oddBrunMoebiusAF (D r : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d =>
    if d ≤ D ∧ d.primeFactors.card ≤ 2 * r + 1 then ((moebius d : ℤ) : ℝ) else 0,
  by simp⟩

/-- Spoof-free odd-order Brun–Vaughan Type-I prime minorant at level `D` and order `2 r + 1`. -/
def oddBrunVaughanMinorant (D r : ℕ) : ArithmeticFunction ℝ :=
  generalizedVaughanTypeI D (oddBrunMoebiusAF D r)

private lemma coprime_prime_prod_brun {p : ℕ} {B : Finset ℕ}
    (hp : p.Prime) (hB : ∀ q ∈ B, q.Prime) (hp_not : p ∉ B) :
    Nat.Coprime p (∏ q ∈ B, q) := by
  refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
  rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
  obtain ⟨q, hqB, hpq⟩ := hdvd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hB q hqB)).mp hpq
  exact hp_not (heq ▸ hqB)

private lemma moebius_prod_primes_brun {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ((moebius (∏ p ∈ A, p) : ℤ) : ℝ) = (-1 : ℝ) ^ A.card := by
  revert hA
  induction A using Finset.induction_on with
  | empty =>
    intro _; simp
  | @insert p B hp_not ih =>
    intro hAB
    have hp : p.Prime := hAB p (mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hAB q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ B, q) := coprime_prime_prod_brun hp hB hp_not
    rw [prod_insert hp_not, card_insert_of_notMem hp_not,
      isMultiplicative_moebius.map_mul_of_coprime hcop,
      Int.cast_mul, ih hB, moebius_apply_prime hp]
    push_cast
    rw [pow_add, pow_one]
    ring

private lemma prod_dvd_of_subset_primeFactors {b : ℕ} {A : Finset ℕ}
    (hA : A ⊆ b.primeFactors) :
    (∏ p ∈ A, p) ∣ b := by
  revert hA
  induction A using Finset.induction_on with
  | empty =>
    intro _; rw [prod_empty]; exact one_dvd b
  | @insert p B hp_not ih =>
    intro hAB
    have hp_mem : p ∈ b.primeFactors := hAB (mem_insert_self p B)
    obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
    have hB_sub : B ⊆ b.primeFactors := fun q hq => hAB (mem_insert_of_mem hq)
    have hB_pr : ∀ q ∈ B, q.Prime := fun q hq => (Nat.mem_primeFactors.mp (hB_sub hq)).1
    have hcop : Nat.Coprime p (∏ q ∈ B, q) := coprime_prime_prod_brun hp_pr hB_pr hp_not
    rw [prod_insert hp_not]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih hB_sub)

private lemma squarefree_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) := by
  intro x hxx
  by_contra hnu
  have hx_ne1 : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  have hprod_pos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hA p hp).pos
  have r_pr : x.minFac.Prime := Nat.minFac_prime hx_ne1
  have hr_dvd_x : x.minFac ∣ x := Nat.minFac_dvd x
  have hrr_dvd : x.minFac * x.minFac ∣ ∏ p ∈ A, p :=
    (Nat.mul_dvd_mul hr_dvd_x hr_dvd_x).trans hxx
  have hr_dvd_prod : x.minFac ∣ ∏ p ∈ A, p :=
    (dvd_mul_right x.minFac x.minFac).trans hrr_dvd
  rw [Prime.dvd_finsetProd_iff r_pr.prime] at hr_dvd_prod
  obtain ⟨p, hpA, hrp⟩ := hr_dvd_prod
  have heq : x.minFac = p := (Nat.prime_dvd_prime_iff_eq r_pr (hA p hpA)).mp hrp
  rw [heq] at hrr_dvd
  have hsp : (∏ q ∈ A, q) = p * ∏ q ∈ A.erase p, q := (Finset.mul_prod_erase A id hpA).symm
  rw [hsp] at hrr_dvd
  have hp_dvd_er : p ∣ ∏ q ∈ A.erase p, q :=
    (Nat.mul_dvd_mul_iff_left (hA p hpA).pos).mp hrr_dvd
  rw [Prime.dvd_finsetProd_iff (hA p hpA).prime] at hp_dvd_er
  obtain ⟨q, hq_er, hpq⟩ := hp_dvd_er
  have hpq_eq : p = q :=
    (Nat.prime_dvd_prime_iff_eq (hA p hpA) (hA q (mem_of_mem_erase hq_er))).mp hpq
  exact (mem_erase.mp (hpq_eq ▸ hq_er)).1 rfl

private lemma primeFactors_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    (∏ p ∈ A, p).primeFactors = A := by
  have hpos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hA p hp).pos
  ext q
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq_pr, hqdvd, _⟩
    rw [Prime.dvd_finsetProd_iff hq_pr.prime] at hqdvd
    obtain ⟨p, hpA, hqp⟩ := hqdvd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr (hA p hpA)).mp hqp
    exact heq ▸ hpA
  · intro hqA
    exact ⟨hA q hqA, Finset.dvd_prod_of_mem id hqA, hpos.ne'⟩

private lemma prod_primeFactors_of_squarefree_aux :
    ∀ d : ℕ, d ≠ 0 → Squarefree d → ∏ p ∈ d.primeFactors, p = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd0 hsq
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have hp : d.minFac.Prime := Nat.minFac_prime hd1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd d
      have hm0 : m ≠ 0 := fun h0 => hd0 (by rw [hm, h0, mul_zero])
      have hm_lt : m < d := by
        have h1 : 1 * m < d.minFac * m :=
          (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hm0)).mpr hp.one_lt
        omega
      have hsq_m : Squarefree m := fun x hxx =>
        hsq x (hxx.trans ⟨d.minFac, by rw [hm, mul_comm]⟩)
      have hp_ndvd_m : ¬ d.minFac ∣ m := by
        intro hpm
        obtain ⟨k, rfl⟩ := hpm
        exact hp.not_isUnit (hsq d.minFac ⟨k, by rw [hm]; ring⟩)
      have hp_notMem : d.minFac ∉ m.primeFactors :=
        fun hmem => hp_ndvd_m (Nat.mem_primeFactors.mp hmem).2.1
      have hpf_eq : d.primeFactors = insert d.minFac m.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, mem_insert]
        constructor
        · rintro ⟨hq_pr, hqdvd, _⟩
          rw [hm] at hqdvd
          rcases hq_pr.dvd_mul.mp hqdvd with h1 | h2
          · left; exact (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp h1
          · right; exact ⟨hq_pr, h2, hm0⟩
        · rintro (rfl | ⟨hq_pr, hqm, _⟩)
          · exact ⟨hp, Nat.minFac_dvd d, hd0⟩
          · exact ⟨hq_pr, hqm.trans ⟨d.minFac, by rw [hm, mul_comm]⟩, hd0⟩
      rw [hpf_eq, prod_insert hp_notMem, ih m hm_lt hm0 hsq_m, ← hm]

/-- **Unconditional nonpositivity of `(ζ * oddBrunMoebiusAF D r)(b)` on `Icc 2 D`:**
because every divisor `d ∣ b` of `b ∈ [2, D]` automatically satisfies `d ≤ b ≤ D`, the level-`D`
cutoff never truncates any divisor of `b`, reducing `(ζ * G_{D, r})(b)` to the untruncated
odd-order pure-Brun sum `-C(ω(b) - 1, 2 r + 1) ≤ 0`. -/
theorem zeta_mul_oddBrunMoebiusAF_nonpos {D : ℕ} (r : ℕ) {b : ℕ} (hb : b ∈ Icc 2 D) :
    ((zeta : ArithmeticFunction ℝ) * oddBrunMoebiusAF D r) b ≤ 0 := by
  obtain ⟨hb2, hbD⟩ := mem_Icc.mp hb
  rw [coe_zeta_mul_apply]
  have hd_leD : ∀ d ∈ b.divisors,
      oddBrunMoebiusAF D r d =
        if d.primeFactors.card ≤ 2 * r + 1 then ((moebius d : ℤ) : ℝ) else 0 := by
    intro d hd
    have hle : d ≤ D := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hbD
    change (if d ≤ D ∧ d.primeFactors.card ≤ 2 * r + 1 then ((moebius d : ℤ) : ℝ) else 0) = _
    by_cases hcard : d.primeFactors.card ≤ 2 * r + 1
    · rw [if_pos ⟨hle, hcard⟩, if_pos hcard]
    · rw [if_neg (fun h => hcard h.2), if_neg hcard]
  rw [sum_congr rfl hd_leD]
  -- Drop non-squarefree divisors (`μ(d) = 0`).
  rw [← Finset.sum_filter_add_sum_filter_not b.divisors Squarefree
    (fun d => if d.primeFactors.card ≤ 2 * r + 1 then ((moebius d : ℤ) : ℝ) else 0)]
  have hnsq_zero :
      ∑ d ∈ b.divisors.filter (fun d => ¬ Squarefree d),
        (if d.primeFactors.card ≤ 2 * r + 1 then ((moebius d : ℤ) : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    have hnsq := (mem_filter.mp hd).2
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, if_t_t]
  rw [hnsq_zero, add_zero]
  -- Biject squarefree divisors of `b` with `T.powerset` (`T = b.primeFactors`).
  let T := b.primeFactors
  have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hbij :
      ∑ d ∈ b.divisors.filter Squarefree,
          (if d.primeFactors.card ≤ 2 * r + 1 then ((moebius d : ℤ) : ℝ) else 0) =
        ∑ A ∈ T.powerset.filter (fun A => A.card ≤ 2 * r + 1), (-1 : ℝ) ^ A.card := by
    rw [sum_filter]
    refine Finset.sum_bij'
      (fun d _ => d.primeFactors)
      (fun A _ => ∏ p ∈ A, p)
      (fun d hd => by
        obtain ⟨hd_div, _⟩ := mem_filter.mp hd
        obtain ⟨hd_dvd, hb_ne0⟩ := Nat.mem_divisors.mp hd_div
        refine mem_powerset.mpr fun p hp => ?_
        obtain ⟨hp_pr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpd.trans hd_dvd, hb_ne0⟩)
      (fun A hA => by
        have hAT : A ⊆ T := mem_powerset.mp hA
        have hApr : ∀ p ∈ A, p.Prime := fun p hp => hT_pr p (hAT hp)
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨prod_dvd_of_subset_primeFactors hAT, by omega⟩,
          squarefree_prod_primes hApr⟩)
      (fun d hd => by
        obtain ⟨hd_div, hsq⟩ := mem_filter.mp hd
        obtain ⟨hd_dvd, hb_ne0⟩ := Nat.mem_divisors.mp hd_div
        have hd0 : d ≠ 0 := fun h0 => hb_ne0 (zero_dvd_iff.mp (h0 ▸ hd_dvd))
        exact prod_primeFactors_of_squarefree_aux d hd0 hsq)
      (fun A hA => primeFactors_prod_primes (fun p hp => hT_pr p ((mem_powerset.mp hA) hp)))
      (fun d hd => by
        obtain ⟨hd_div, hsq⟩ := mem_filter.mp hd
        obtain ⟨hd_dvd, hb_ne0⟩ := Nat.mem_divisors.mp hd_div
        have hd0 : d ≠ 0 := fun h0 => hb_ne0 (zero_dvd_iff.mp (h0 ▸ hd_dvd))
        have hd_eq := (prod_primeFactors_of_squarefree_aux d hd0 hsq).symm
        have hpf_pr : ∀ p ∈ d.primeFactors, p.Prime :=
          fun p hp => (Nat.mem_primeFactors.mp hp).1
        conv_lhs => rw [hd_eq]
        rw [primeFactors_prod_primes hpf_pr, moebius_prod_primes_brun hpf_pr])
  rw [hbij]
  -- Pair subsets of `T` around `q₀ = b.minFac ∈ T` to evaluate to `-C(|T| - 1, 2 r + 1) ≤ 0`.
  let q₀ := b.minFac
  have hq₀_pr : q₀.Prime := Nat.minFac_prime (by omega)
  have hq₀T : q₀ ∈ T := Nat.mem_primeFactors.mpr ⟨hq₀_pr, Nat.minFac_dvd b, by omega⟩
  let T' := T.erase q₀
  let m := 2 * r + 1
  change ∑ A ∈ T.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card ≤ 0
  rw [← Finset.sum_filter_add_sum_filter_not
    (T.powerset.filter (fun A => A.card ≤ m)) (fun A => q₀ ∈ A)
    (fun A => (-1 : ℝ) ^ A.card)]
  have hin :
      ∑ A ∈ (T.powerset.filter (fun A => A.card ≤ m)).filter (fun A => q₀ ∈ A),
          (-1 : ℝ) ^ A.card =
        -(∑ B ∈ T'.powerset.filter (fun B => B.card < m), (-1 : ℝ) ^ B.card) := by
    rw [← sum_neg_distrib]
    refine Finset.sum_bij'
      (fun A _ => A.erase q₀)
      (fun B _ => insert q₀ B)
      (fun A hA => by
        obtain ⟨⟨hAT_p, hle⟩, hqA⟩ := mem_filter.mp hA
        have hAT : A ⊆ T := mem_powerset.mp hAT_p
        have _hpos : 0 < A.card := card_pos.mpr ⟨q₀, hqA⟩
        have hlt : (A.erase q₀).card < m := by rw [card_erase_of_mem hqA]; omega
        refine mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, hlt⟩
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hAT (mem_of_mem_erase hx)⟩)
      (fun B hB => by
        obtain ⟨hBT'_p, hlt⟩ := mem_filter.mp hB
        have hBT' : B ⊆ T' := mem_powerset.mp hBT'_p
        have hnq : q₀ ∉ B := fun h => (mem_erase.mp (hBT' h)).1 rfl
        have hle : (insert q₀ B).card ≤ m := by rw [card_insert_of_notMem hnq]; omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_, hle⟩,
          mem_insert_self q₀ B⟩
        rcases mem_insert.mp hx with hxq | hxB
        · rw [hxq]; exact hq₀T
        · exact mem_of_mem_erase (hBT' hxB))
      (fun A hA => insert_erase (mem_filter.mp hA).2)
      (fun B hB => erase_insert
        (fun h => (mem_erase.mp ((mem_powerset.mp (mem_filter.mp hB).1) h)).1 rfl))
      (fun A hA => by
        have hqA : q₀ ∈ A := (mem_filter.mp hA).2
        have hcard : A.card = (A.erase q₀).card + 1 := by
          have _hp : 0 < A.card := card_pos.mpr ⟨q₀, hqA⟩
          rw [card_erase_of_mem hqA]; omega
        rw [hcard, pow_add, pow_one]
        ring)
  have hout :
      (T.powerset.filter (fun A => A.card ≤ m)).filter (fun A => ¬ q₀ ∈ A) =
        T'.powerset.filter (fun B => B.card ≤ m) := by
    ext B
    simp only [mem_filter, mem_powerset, T']
    constructor
    · rintro ⟨⟨hBT, hle⟩, hnq⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun hx0 => hnq (hx0 ▸ hx), hBT hx⟩, hle⟩
    · rintro ⟨hBT', hle⟩
      exact ⟨⟨fun x hx => mem_of_mem_erase (hBT' hx), hle⟩,
        fun hqB => (mem_erase.mp (hBT' hqB)).1 rfl⟩
  rw [hin, hout]
  have hsplit_m := (Finset.sum_filter_add_sum_filter_not
    (T'.powerset.filter (fun B => B.card ≤ m)) (fun B => B.card = m)
    (fun B => (-1 : ℝ) ^ B.card)).symm
  have heq_m :
      (T'.powerset.filter (fun B => B.card ≤ m)).filter (fun B => B.card = m) =
        T'.powerset.filter (fun B => B.card = m) := by
    ext B; simp only [mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le⟩, h2⟩⟩
  have hlt_m :
      (T'.powerset.filter (fun B => B.card ≤ m)).filter (fun B => ¬ B.card = m) =
        T'.powerset.filter (fun B => B.card < m) := by
    ext B; simp only [mem_filter]
    exact ⟨fun ⟨⟨h1, hle⟩, hne⟩ => ⟨h1, lt_of_le_of_ne hle hne⟩,
      fun ⟨h1, hlt⟩ => ⟨⟨h1, hlt.le⟩, hlt.ne⟩⟩
  rw [heq_m, hlt_m] at hsplit_m
  have hodd_nonpos :
      ∑ B ∈ T'.powerset.filter (fun B => B.card = m), (-1 : ℝ) ^ B.card ≤ 0 := by
    refine Finset.sum_nonpos fun B hB => ?_
    rw [(mem_filter.mp hB).2]
    dsimp only [m]
    rw [pow_add, pow_mul]
    norm_num
  linarith [hsplit_m, hodd_nonpos]

/-- **Spoof-free odd-order Brun–Vaughan prime minorant inequality (`M ≥ 1`, `⌊√M⌋ < n ≤ M`):**
for **every** order `r : ℕ` (including `r = 0`, supported solely on `{1}` and primes `p ≤ ⌊√M⌋`),
`oddBrunVaughanMinorant ⌊√M⌋ r n ≤ Λ(n)` across all `n ∈ (⌊√M⌋, M]`. -/
theorem oddBrunVaughanMinorant_le_vonMangoldt {M n : ℕ} (hM : 1 ≤ M) (r : ℕ)
    (hDn : Nat.sqrt M < n) (hnM : n ≤ M) :
    oddBrunVaughanMinorant (Nat.sqrt M) r n ≤ (vonMangoldt : ArithmeticFunction ℝ) n := by
  have hD1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.mpr hM
  have hG1 : oddBrunMoebiusAF (Nat.sqrt M) r 1 = 1 := by
    change (if 1 ≤ Nat.sqrt M ∧ (1 : ℕ).primeFactors.card ≤ 2 * r + 1
      then ((moebius 1 : ℤ) : ℝ) else 0) = 1
    have hpf1 : (1 : ℕ).primeFactors = ∅ := Nat.primeFactors_one
    rw [hpf1, card_empty, if_pos ⟨hD1, Nat.zero_le _⟩]
    simp
  exact generalizedVaughanTypeI_le_vonMangoldt_of_zeta_mul_nonpos hDn hnM hG1
    (fun b hb => zeta_mul_oddBrunMoebiusAF_nonpos r hb)

/-- **Exact prime evaluation of `oddBrunVaughanMinorant` (`M ≥ 1`, `q > ⌊√M⌋` prime):**
`oddBrunVaughanMinorant ⌊√M⌋ r q = log q` for every `r : ℕ` and prime `q > ⌊√M⌋`. -/
theorem oddBrunVaughanMinorant_prime_eq {M q : ℕ} (hM : 1 ≤ M) (r : ℕ)
    (hq : q.Prime) (hDq : Nat.sqrt M < q) :
    oddBrunVaughanMinorant (Nat.sqrt M) r q = Real.log (q : ℝ) := by
  have hD1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.mpr hM
  have hsupp : ∀ d : ℕ, Nat.sqrt M < d → oddBrunMoebiusAF (Nat.sqrt M) r d = 0 := by
    intro d hd
    change (if d ≤ Nat.sqrt M ∧ d.primeFactors.card ≤ 2 * r + 1
      then ((moebius d : ℤ) : ℝ) else 0) = 0
    exact if_neg (fun h => not_le_of_gt hd h.1)
  have hG1 : oddBrunMoebiusAF (Nat.sqrt M) r 1 = 1 := by
    change (if 1 ≤ Nat.sqrt M ∧ (1 : ℕ).primeFactors.card ≤ 2 * r + 1
      then ((moebius 1 : ℤ) : ℝ) else 0) = 1
    rw [Nat.primeFactors_one, card_empty, if_pos ⟨hD1, Nat.zero_le _⟩]
    simp
  unfold oddBrunVaughanMinorant
  rw [generalizedVaughanTypeI_prime_eq hsupp hq hDq hDq, hG1, one_mul]

/-- **Finite-order stabilization (`⌊√M⌋ < 2^(2 r + 2)`):**
as soon as `⌊√M⌋ < 2^(2 r + 2)`, `oddBrunVaughanMinorant ⌊√M⌋ r n` coincides identically with
`Λ(n)` across every `n ∈ (⌊√M⌋, M]`. -/
theorem oddBrunVaughanMinorant_eq_vonMangoldt_of_pow_gt {M r n : ℕ}
    (hpow : Nat.sqrt M < 2 ^ (2 * r + 2)) (hDn : Nat.sqrt M < n) (hnM : n ≤ M) :
    oddBrunVaughanMinorant (Nat.sqrt M) r n = (vonMangoldt : ArithmeticFunction ℝ) n := by
  let D : ℕ := Nat.sqrt M
  have hG_eq :
      oddBrunMoebiusAF D r = RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D := by
    ext d
    change (if d ≤ D ∧ d.primeFactors.card ≤ 2 * r + 1 then ((moebius d : ℤ) : ℝ) else 0) =
      RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D d
    rw [RHTower.Sieve.truncAF_apply]
    by_cases hdD : d ≤ D
    · rw [if_pos hdD, ArithmeticFunction.intCoe_apply]
      by_cases hsq : Squarefree d
      · rcases eq_or_ne d 0 with rfl | hd0
        · exact False.elim (hsq.ne_zero rfl)
        · have hcard_le : d.primeFactors.card ≤ 2 * r + 1 := by
            have h2pow : 2 ^ d.primeFactors.card ≤ d := by
              calc
                2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := (prod_const 2).symm
                _ ≤ ∏ p ∈ d.primeFactors, p :=
                  Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
                    (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
                _ = d := prod_primeFactors_of_squarefree_aux d hd0 hsq
            have hlt_pow : 2 ^ d.primeFactors.card < 2 ^ (2 * r + 2) := lt_of_le_of_lt (h2pow.trans hdD) hpow
            by_contra hgt
            have hge : 2 ^ (2 * r + 2) ≤ 2 ^ d.primeFactors.card :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rw [if_pos ⟨hdD, hcard_le⟩]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, if_t_t]
    · rw [if_neg (fun h => hdD h.1), if_neg hdD]
  unfold oddBrunVaughanMinorant
  change generalizedVaughanTypeI D (oddBrunMoebiusAF D r) n = _
  rw [hG_eq]
  have hv := vonMangoldt_eq_generalizedVaughanTypeI_add_rem hDn
    (RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D)
  have hn_lt : n < (D + 1) * (D + 1) := lt_of_le_of_lt hnM (lt_succ_sqrt_sq_aux M)
  have hrem0 :
      ((vonMangoldt - RHTower.Sieve.truncAF vonMangoldt D) *
        ((1 : ArithmeticFunction ℝ) -
          (zeta : ArithmeticFunction ℝ) *
            RHTower.Sieve.truncAF (moebius : ArithmeticFunction ℝ) D)) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun ab hab => ?_
    obtain ⟨hprod, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have hb1 : 1 ≤ ab.2 :=
      Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hprod, h0, mul_zero])
    by_cases ha : ab.1 ≤ D
    · rw [RHTower.Sieve.vonMangoldt_sub_truncAF_eq_zero ha, zero_mul]
    · have hbD : ab.2 ≤ D := by
        by_contra hgt
        have hsq : (D + 1) * (D + 1) ≤ ab.1 * ab.2 := Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [RHTower.Sieve.one_sub_zeta_mul_truncAF_moebius_apply_eq_zero hb1 hbD, mul_zero]
  linarith [hv, hrem0]

#print axioms generalized_vaughan_identity
#print axioms vonMangoldt_eq_generalizedVaughanTypeI_add_rem
#print axioms generalizedVaughanTypeI_prime_eq
#print axioms generalizedVaughanTypeI_mixedSemiprime_eq_prime_of_gt_support
#print axioms generalizedVaughanTypeI_prime_nonpos_of_composite_nonpos
#print axioms generalizedVaughanTypeI_le_vonMangoldt_of_zeta_mul_nonpos
#print axioms zeta_mul_oddBrunMoebiusAF_nonpos
#print axioms oddBrunVaughanMinorant_le_vonMangoldt
#print axioms oddBrunVaughanMinorant_prime_eq
#print axioms oddBrunVaughanMinorant_eq_vonMangoldt_of_pow_gt

end
end GaloisForLFunctions.Goldbach.Parity
