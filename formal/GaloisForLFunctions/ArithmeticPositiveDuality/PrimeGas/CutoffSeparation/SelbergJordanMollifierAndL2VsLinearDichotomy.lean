import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.RealAxisFloorQuotientRulerAndThermalCollapse
import GaloisForLFunctions.RHTower.DampedMobiusSumsZeroFree
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.BertrandPoleObstructionAndBarbanVehovConvergence

/-!
# Selberg–Jordan Real-Axis Mollifier Duality, Unconditional `L²` Tail Exhaustion Across `σ > 1 / 2`, and the Linear Evaluation `IsRuler` Dichotomy

This module establishes the sharp structural separation between diagonal Dirichlet `L²`
mollification and zero-free strip exclusion on the real axis `σ ∈ (1 / 2, 1)`:

1. **Exact Selberg–Jordan diagonalization and Pythagorean global optimality
   (`selbergJordanWeight_at_one`, `selbergDirichletL2_pythagorean_identity`)**:
   - Defining the Jordan power totient `J_a = μ * powAF a` (`a > 0`), the Selberg–Jordan mass
     `G_D(2σ) = ∑_{1 ≤ r ≤ D} μ(r)^2 / J_{2σ}(r) ≥ 1`, and the Selberg weight `λ_{D, σ}` on
     `[1, D]`, every real weight `c` supported on `[1, D]` with `c(1) = 1` satisfies the exact
     Pythagorean identity
     `∑'_{n : ℕ} ((1 * c)(n))^2 n^{-2σ} - ζ_ℝ(2σ) / G_D(2σ) = ζ_ℝ(2σ) ∑_{1 ≤ r ≤ D} J_{2σ}(r) (y_r(c) - μ(r) / (J_{2σ}(r) G_D(2σ)))^2 ≥ 0`,
     attaining its unique global minimum `ζ_ℝ(2σ) / G_D(2σ)` at `c = λ_{D, σ}`.

2. **Unconditional radical squeeze and explicit power-rate `L²` tail exhaustion across ALL
   `σ > 1 / 2` (`selbergJordanMass_radical_squeeze`,
   `selbergDirichletL2Tail_le_rpow_and_tendsto_zero`)**:
   - Grouping `ℕ_{≥ 1}` by squarefree radical gives `∑_{1 ≤ n ≤ D} n^{-2σ} ≤ G_D(2σ) ≤ ζ_ℝ(2σ)`
     for **every** `σ > 1 / 2` and `D ≥ 1` (even if `σ < zeroReSup`), so the `n ≥ 2` Dirichlet `L²`
     tail satisfies `0 ≤ ∑_{n ≥ 2} ((1 * λ_{D, σ})(n))^2 n^{-2σ} = ζ_ℝ(2σ) / G_D(2σ) - 1 ≤ D^{1 - 2σ} / (2σ - 1) → 0`
     unconditionally across the entire right half-plane `σ > 1 / 2`.

3. **Exact finite Jordan–Selberg linear duality and the `L²`-vs.-linear abscissa dichotomy
   (`sum_selbergJordanWeight_rpow_neg_eq`,
   `not_bddAbove_selbergJordanLinearEval_of_lt_zeroReSup`,
   `bddAbove_selbergJordanLinearEval_of_zeroReSup_lt`,
   `isRuler_selbergJordanLinearBounded`,
   `selbergJordanLinearBounded_sub_69993_seed`,
   `rh_iff_selbergJordanLinearBounded_sub_69993`)**:
   - Evaluating the same `L²`-minimizing weight `λ_{D, σ}` linearly at `d ↦ d^{-σ}` yields the
     exact finite identity
     `∑_{1 ≤ d ≤ D} λ_{D, σ}(d) d^{-σ} = G_D(2σ)⁻¹ ∑_{1 ≤ r ≤ D} μ(r) / ∏_{p ∣ r} (p^σ + 1) = G_D(2σ)⁻¹ ∑_{1 ≤ r ≤ D} r^{-σ} dampedMobius f_σ r`
     (`f_σ(p) = (1 + p^{-σ})⁻¹`).
   - Consequently, `D ↦ |∑_{1 ≤ d ≤ D} λ_{D, σ}(d) d^{-σ}|` is unbounded above for every
     `1 / 2 < σ < zeroReSup` and bounded above for every `σ > zeroReSup`, forming an exact
     `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)` and reducing `RiemannHypothesis` to boundedness
     of the `L²`-optimal Selberg polynomial across `σ ∈ (1 / 2, 69993 / 80000]`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Filter Finset MeasureTheory Set Real
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Jordan Power Totient `jordanRpow` and Selberg–Jordan Sieve Weight -/

/-- Multiplicative real power arithmetic function `n ↦ n^a` (`0 ↦ 0`). -/
def powAF (a : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n : ℝ) ^ a, if_pos rfl⟩

/-- Jordan power totient `J_a = μ * powAF a`, satisfying `∑_{r ∣ n} J_a(r) = n^a` (`n ≥ 1`). -/
def jordanRpow (a : ℝ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * powAF a

/-- Real zeta series `ζ_ℝ(s) = ∑'_{n : ℕ} (if n = 0 then 0 else n^{-s})` on `s > 1`. -/
def realZetaSeries (s : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (n : ℝ) ^ (-s)

/-- Selberg–Jordan mass `G_D(2σ) = ∑_{1 ≤ r ≤ D} μ(r)^2 / J_{2σ}(r)`. -/
def selbergJordanMass (D : ℕ) (σ : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 D, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / jordanRpow (2 * σ) r

/-- Selberg–Jordan `L²`-minimizing sieve weight `λ_{D, σ}` supported on `[1, D]`. -/
def selbergJordanWeight (D : ℕ) (σ : ℝ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ d ≤ D then
    ((d : ℝ) ^ (2 * σ) / selbergJordanMass D σ) *
      ∑ k ∈ Finset.Icc 1 (D / d),
        ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius (d * k) : ℝ)) /
          jordanRpow (2 * σ) (d * k)
  else 0

/-- Diagonalized Selberg coordinate `y_r(c) = ∑_{1 ≤ k ≤ ⌊D / r⌋} c(r k) (r k)^{-2σ}`. -/
def selbergDiagCoord (D : ℕ) (σ : ℝ) (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (D / r), c (r * k) * ((r * k : ℕ) : ℝ) ^ (-(2 * σ))

/-- Infinite Dirichlet `L²` quadratic form `∑'_{n : ℕ} ((1 * c)(n))^2 n^{-2σ}` (`n ≥ 1`). -/
def selbergDirichletL2Form (σ : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else
    (∑ d ∈ n.divisors, c d) ^ 2 * (n : ℝ) ^ (-(2 * σ))

/-- `n ≥ 2` tail of the Dirichlet `L²` quadratic form `∑'_{n ≥ 2} ((1 * c)(n))^2 n^{-2σ}`. -/
def selbergDirichletL2Tail (σ : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, if n ≤ 1 then 0 else
    (∑ d ∈ n.divisors, c d) ^ 2 * (n : ℝ) ^ (-(2 * σ))

/-- Real-axis Dirichlet linear evaluation `Q_{D, λ_{D, σ}}(σ) = ∑_{1 ≤ d ≤ D} λ_{D, σ}(d) d^{-σ}`. -/
def selbergJordanLinearEval (D : ℕ) (σ : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, selbergJordanWeight D σ d * (d : ℝ) ^ (-σ)

private lemma isMultiplicative_powAF (a : ℝ) : (powAF a).IsMultiplicative := by
  refine ⟨?_, fun {m n} _ => ?_⟩
  · change (if (1 : ℕ) = 0 then 0 else ((1 : ℕ) : ℝ) ^ a) = 1
    simp
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [powAF]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [powAF]
    change (if m * n = 0 then 0 else ((m * n : ℕ) : ℝ) ^ a) =
      (if m = 0 then 0 else (m : ℝ) ^ a) * (if n = 0 then 0 else (n : ℝ) ^ a)
    rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

private lemma isMultiplicative_jordanRpow (a : ℝ) : (jordanRpow a).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.mul (isMultiplicative_powAF a)

private lemma coe_real_zeta_mul_moebius :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) = 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply]
    simp_rw [ArithmeticFunction.intCoe_apply]
    have hcast :
        (∑ x ∈ n.divisors, (ArithmeticFunction.moebius x : ℝ)) =
          ((∑ x ∈ n.divisors, ArithmeticFunction.moebius x : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, ← ArithmeticFunction.coe_zeta_mul_apply,
      ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
    split_ifs <;> simp

private lemma zeta_mul_jordanRpow (a : ℝ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jordanRpow a = powAF a := by
  unfold jordanRpow
  rw [← mul_assoc, coe_real_zeta_mul_moebius, one_mul]

private lemma sum_divisors_jordanRpow {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    (∑ r ∈ n.divisors, jordanRpow a r) = (n : ℝ) ^ a := by
  have h := congrFun (congrArg DFunLike.coe (zeta_mul_jordanRpow a)) n
  change ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jordanRpow a) n = powAF a n at h
  rw [ArithmeticFunction.coe_zeta_mul_apply] at h
  rw [h]
  change (if n = 0 then 0 else (n : ℝ) ^ a) = (n : ℝ) ^ a
  rw [if_neg (by omega)]

private lemma jordanRpow_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a : ℝ) :
    jordanRpow a (p ^ k) = ((p ^ (k - 1) : ℕ) : ℝ) ^ a * ((p : ℝ) ^ a - 1) := by
  unfold jordanRpow
  rw [_root_.RHTower.DampedMobius.mul_apply_prime_pow _ _ hp k]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have htail : ∀ j : ℕ,
      (∑ x ∈ Finset.range (j + 2),
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) (p ^ x)) *
          powAF a (p ^ (j + 1 - x))) =
      powAF a (p ^ (j + 1)) - powAF a (p ^ j) := by
    intro j
    have hzero : ∀ x ∈ Finset.Ico 2 (j + 2),
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) (p ^ x)) *
          powAF a (p ^ (j + 1 - x)) = 0 := by
      intro x hx
      have hx2 : 2 ≤ x := (Finset.mem_Ico.mp hx).1
      rw [ArithmeticFunction.intCoe_apply,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega),
        Int.cast_zero, zero_mul]
    have hsplit : Finset.range (j + 2) = Finset.range 2 ∪ Finset.Ico 2 (j + 2) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (j + 2)) := by
      rw [Finset.disjoint_left]; intro x a1 a2; rw [Finset.mem_range] at a1; rw [Finset.mem_Ico] at a2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hzero, add_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, one_mul, Nat.sub_zero, pow_one, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one, neg_one_mul,
      Nat.add_sub_cancel]
    ring
  rw [show m + 1 + 1 = m + 2 by omega, htail m, Nat.add_sub_cancel]
  have hp_ne : ∀ r : ℕ, p ^ r ≠ 0 := fun r => pow_ne_zero r hp.ne_zero
  change (if p ^ (m + 1) = 0 then 0 else ((p ^ (m + 1) : ℕ) : ℝ) ^ a) -
      (if p ^ m = 0 then 0 else ((p ^ m : ℕ) : ℝ) ^ a) =
    ((p ^ m : ℕ) : ℝ) ^ a * ((p : ℝ) ^ a - 1)
  rw [if_neg (hp_ne (m + 1)), if_neg (hp_ne m), pow_succ, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

private lemma jordanRpow_pos {a : ℝ} (ha : 0 < a) {r : ℕ} (hr : 1 ≤ r) :
    0 < jordanRpow a r := by
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    rw [(isMultiplicative_jordanRpow a).map_one]
    exact zero_lt_one
  | prime_pow p k hp hk =>
    rw [jordanRpow_prime_pow hp hk a]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpa : (1 : ℝ) < (p : ℝ) ^ a := Real.one_lt_rpow hp1 ha
    have hpk_pos : (0 : ℝ) < ((p ^ (k - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
    exact mul_pos (Real.rpow_pos_of_pos hpk_pos a) (by linarith)
  | coprime m n hm hn hcop ih_m ih_n =>
    rw [(isMultiplicative_jordanRpow a).map_mul_of_coprime hcop]
    exact mul_pos (ih_m hm.le) (ih_n hn.le)

private lemma jordanRpow_eq_prod_of_squarefree (a : ℝ) {r : ℕ} (hr0 : r ≠ 0) (hsq : Squarefree r) :
    jordanRpow a r = ∏ p ∈ r.primeFactors, ((p : ℝ) ^ a - 1) := by
  revert hr0 hsq
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => intro h0; exact absurd rfl h0
  | one =>
    intro _ _
    rw [(isMultiplicative_jordanRpow a).map_one, Nat.primeFactors_one, Finset.prod_empty]
  | prime_pow p k hp hk =>
    intro _ hsq_pk
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hdvd : p * p ∣ p ^ k := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
        rw [pow_add, sq]; exact dvd_mul_right _ _
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq_pk p hdvd))
    subst hk1
    rw [jordanRpow_prime_pow hp le_rfl a, Nat.sub_self, pow_zero, Nat.cast_one, Real.one_rpow,
      one_mul, pow_one, hp.primeFactors, Finset.prod_singleton]
  | coprime m n hm hn hcop ih_m ih_n =>
    intro _ hsq_mn
    have hsq_m : Squarefree m := hsq_mn.squarefree_of_dvd (dvd_mul_right m n)
    have hsq_n : Squarefree n := hsq_mn.squarefree_of_dvd (dvd_mul_left n m)
    rw [(isMultiplicative_jordanRpow a).map_mul_of_coprime hcop,
      ih_m (by omega) hsq_m, ih_n (by omega) hsq_n,
      hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

private lemma one_le_selbergJordanMass {D : ℕ} (hD : 1 ≤ D) {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ selbergJordanMass D σ := by
  unfold selbergJordanMass
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨le_rfl, hD⟩
  have hterm1 : (((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / jordanRpow (2 * σ) 1) = 1 := by
    rw [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow,
      (isMultiplicative_jordanRpow (2 * σ)).map_one, div_one]
  calc (1 : ℝ) = ((ArithmeticFunction.moebius 1 : ℝ) ^ 2) / jordanRpow (2 * σ) 1 := hterm1.symm
    _ ≤ ∑ r ∈ Finset.Icc 1 D, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / jordanRpow (2 * σ) r := by
        refine Finset.single_le_sum (f := fun r => ((ArithmeticFunction.moebius r : ℝ) ^ 2) / jordanRpow (2 * σ) r)
          (fun r hr => ?_) h1_mem
        exact div_nonneg (sq_nonneg _)
          (jordanRpow_pos (by linarith) (Finset.mem_Icc.mp hr).1).le

/-! ### Part 2: Finite Möbius Inversion on `[1, D]` and Exact Selberg–Jordan Pythagorean Identity -/

private lemma moebius_inversion_on_Icc {D : ℕ} {g : ℕ → ℝ} :
    let y : ℕ → ℝ := fun r => ∑ k ∈ Finset.Icc 1 (D / r), g (r * k)
    (∀ d ∈ Finset.Icc 1 D,
      g d = ∑ k ∈ Finset.Icc 1 (D / d), (ArithmeticFunction.moebius k : ℝ) * y (d * k)) ∧
    (1 ≤ D → (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) * y r) = g 1) := by
  intro y
  -- General identity for fixed `d ∈ [1, D]`: `∑_{1 ≤ k ≤ ⌊D / d⌋} μ(k) y(d k) = g(d)`.
  have hinv_d : ∀ d : ℕ, 1 ≤ d → d ≤ D →
      (∑ k ∈ Finset.Icc 1 (D / d), (ArithmeticFunction.moebius k : ℝ) * y (d * k)) = g d := by
    intro d hd1 hdD
    dsimp only [y]
    -- Reindex `(k, j)` with `1 ≤ k ≤ D / d`, `1 ≤ j ≤ D / (d * k)` by `m = k * j ∈ [1, D / d]` and `k ∣ m`.
    set Q : ℕ := D / d
    have hQ1 : 1 ≤ Q := Nat.div_pos hdD hd1
    have hsigma :
        (∑ k ∈ Finset.Icc 1 Q,
            (ArithmeticFunction.moebius k : ℝ) *
              ∑ j ∈ Finset.Icc 1 (D / (d * k)), g ((d * k) * j)) =
          ∑ m ∈ Finset.Icc 1 Q,
            g (d * m) * ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ) := by
      have hlhs :
          (∑ k ∈ Finset.Icc 1 Q,
              (ArithmeticFunction.moebius k : ℝ) *
                ∑ j ∈ Finset.Icc 1 (D / (d * k)), g ((d * k) * j)) =
            ∑ p ∈ (Finset.Icc 1 Q).sigma (fun k => Finset.Icc 1 (D / (d * k))),
              (ArithmeticFunction.moebius p.1 : ℝ) * g (d * (p.1 * p.2)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
      have hrhs :
          (∑ m ∈ Finset.Icc 1 Q,
              g (d * m) * ∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) =
            ∑ r ∈ (Finset.Icc 1 Q).sigma (fun m => m.divisors),
              (ArithmeticFunction.moebius r.2 : ℝ) * g (d * r.1) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hlhs, hrhs]
      refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun r => ⟨r.2, r.1 / r.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨k, j⟩ hp
        obtain ⟨hk, hj⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
        have hdk_pos : 0 < d * k := Nat.mul_pos hd1 hk1
        have hprod_D : (d * k) * j ≤ D := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdk_pos).mp hj_hi
        have hkj_Q : k * j ≤ Q := by
          dsimp only [Q]
          exact (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, ← mul_assoc]; exact hprod_D)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hj1, hkj_Q⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right k j, Nat.ne_zero_of_lt (Nat.mul_pos hk1 hj1)⟩⟩
      · rintro ⟨m, k⟩ hr
        obtain ⟨hm, hk_div⟩ := Finset.mem_sigma.mp hr
        obtain ⟨hm1, hmQ⟩ := Finset.mem_Icc.mp hm
        have hk_dvd : k ∣ m := (Nat.mem_divisors.mp hk_div).1
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_dvd hm1
        have hkQ : k ≤ Q := (Nat.le_of_dvd hm1 hk_dvd).trans hmQ
        have hdm_D : d * m ≤ D := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hmQ
        have hquot_hi : m / k ≤ D / (d * k) := by
          refine (Nat.le_div_iff_mul_le (Nat.mul_pos hd1 hk1)).mpr ?_
          calc (m / k) * (d * k) = d * (k * (m / k)) := by ring
            _ = d * m := by rw [Nat.mul_div_cancel' hk_dvd]
            _ ≤ D := hdm_D
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkQ⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hk_dvd) hk1, hquot_hi⟩⟩
      · rintro ⟨k, j⟩ hp
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right j hk1))
      · rintro ⟨m, k⟩ hr
        have hk_dvd : k ∣ m := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hr).2).1
        exact Sigma.ext (Nat.mul_div_cancel' hk_dvd) (heq_of_eq rfl)
      · rintro ⟨_, _⟩ _; rfl
    rw [hsigma]
    have hmoeb : ∀ m ∈ Finset.Icc 1 Q,
        g (d * m) * (∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) =
          if m = 1 then g d else 0 := by
      intro m _
      have hcast : (∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) =
          ((∑ k ∈ m.divisors, ArithmeticFunction.moebius k : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
      split_ifs with hm1
      · subst hm1; simp
      · simp
    rw [Finset.sum_congr rfl hmoeb, Finset.sum_ite_eq' (Finset.Icc 1 Q) 1 (fun _ => g d),
      if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩)]
  refine ⟨fun d hd => (hinv_d d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2).symm,
    fun hD1 => ?_⟩
  have h1 := hinv_d 1 le_rfl hD1
  simpa only [Nat.div_one, one_mul] using h1

private lemma selbergDiagCoord_selbergJordanWeight
    {D : ℕ} (hD : 1 ≤ D) {σ : ℝ} (hσ : 0 < σ) {r : ℕ} (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    selbergDiagCoord D σ (selbergJordanWeight D σ) r =
      (ArithmeticFunction.moebius r : ℝ) / (jordanRpow (2 * σ) r * selbergJordanMass D σ) := by
  have hG_pos : 0 < selbergJordanMass D σ := lt_of_lt_of_le zero_lt_one (one_le_selbergJordanMass hD hσ)
  unfold selbergDiagCoord
  -- Apply `moebius_inversion_on_Icc` backwards: define `y_star m := if 1 ≤ m ∧ m ≤ D then μ(m) / (J_{2σ}(m) G_D) else 0`
  -- and let `g_star d := ∑_{1 ≤ k ≤ D / d} μ(k) y_star(d k)`. Notice `g_star` vanishes for `d > D`? Wait:
  -- even simpler, evaluate the double sum `∑_{1 ≤ k ≤ D / r} ∑_{1 ≤ j ≤ D / (r * k)} μ(j) y_star(r * k * j)` directly!
  let y_star (m : ℕ) : ℝ :=
    (ArithmeticFunction.moebius m : ℝ) / (jordanRpow (2 * σ) m * selbergJordanMass D σ)
  have hweight_eq : ∀ d ∈ Finset.Icc 1 D,
      selbergJordanWeight D σ d * (d : ℝ) ^ (-(2 * σ)) =
        ∑ j ∈ Finset.Icc 1 (D / d), (ArithmeticFunction.moebius j : ℝ) * y_star (d * j) := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    unfold selbergJordanWeight
    rw [if_pos ⟨hd1, hdD⟩, mul_right_comm, div_mul_eq_mul_div,
      ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [y_star]
    ring
  have hcongr :
      (∑ k ∈ Finset.Icc 1 (D / r),
          selbergJordanWeight D σ (r * k) * ((r * k : ℕ) : ℝ) ^ (-(2 * σ))) =
        ∑ k ∈ Finset.Icc 1 (D / r),
          ∑ j ∈ Finset.Icc 1 (D / (r * k)),
            (ArithmeticFunction.moebius j : ℝ) * y_star ((r * k) * j) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
    have hrk_D : r * k ≤ D := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr1).mp hk_hi
    exact hweight_eq (r * k) (Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hk1, hrk_D⟩)
  rw [hcongr]
  -- Group `(k, j)` by `m = k * j ∈ [1, D / r]` and `j ∣ m`!
  set Q : ℕ := D / r
  have hQ1 : 1 ≤ Q := Nat.div_pos hrD hr1
  have hsigma :
      (∑ k ∈ Finset.Icc 1 Q,
          ∑ j ∈ Finset.Icc 1 (D / (r * k)),
            (ArithmeticFunction.moebius j : ℝ) * y_star ((r * k) * j)) =
        ∑ m ∈ Finset.Icc 1 Q,
          y_star (r * m) * ∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ) := by
    have hlhs :
        (∑ k ∈ Finset.Icc 1 Q,
            ∑ j ∈ Finset.Icc 1 (D / (r * k)),
              (ArithmeticFunction.moebius j : ℝ) * y_star ((r * k) * j)) =
          ∑ p ∈ (Finset.Icc 1 Q).sigma (fun k => Finset.Icc 1 (D / (r * k))),
            (ArithmeticFunction.moebius p.2 : ℝ) * y_star (r * (p.1 * p.2)) := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
    have hrhs :
        (∑ m ∈ Finset.Icc 1 Q,
            y_star (r * m) * ∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ)) =
          ∑ q ∈ (Finset.Icc 1 Q).sigma (fun m => m.divisors),
            (ArithmeticFunction.moebius q.2 : ℝ) * y_star (r * q.1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.2⟩) (fun q => ⟨q.1 / q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hp
      obtain ⟨hk, hj⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
      have hprod_D : (r * k) * j ≤ D := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le (Nat.mul_pos hr1 hk1)).mp hj_hi
      have hkj_Q : k * j ≤ Q :=
        (Nat.le_div_iff_mul_le hr1).mpr (by rw [mul_comm, ← mul_assoc]; exact hprod_D)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hj1, hkj_Q⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left j k, Nat.ne_zero_of_lt (Nat.mul_pos hk1 hj1)⟩⟩
    · rintro ⟨m, j⟩ hq
      obtain ⟨hm, hj_div⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hm1, hmQ⟩ := Finset.mem_Icc.mp hm
      have hj_dvd : j ∣ m := (Nat.mem_divisors.mp hj_div).1
      have hj1 : 1 ≤ j := Nat.pos_of_dvd_of_pos hj_dvd hm1
      have hquot1 : 1 ≤ m / j := Nat.div_pos (Nat.le_of_dvd hm1 hj_dvd) hj1
      have hquotQ : m / j ≤ Q := (Nat.div_le_self m j).trans hmQ
      have hrm_D : r * m ≤ D := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr1).mp hmQ
      have hj_hi : j ≤ D / (r * (m / j)) := by
        refine (Nat.le_div_iff_mul_le (Nat.mul_pos hr1 hquot1)).mpr ?_
        calc j * (r * (m / j)) = r * ((m / j) * j) := by ring
          _ = r * m := by rw [Nat.div_mul_cancel hj_dvd]
          _ ≤ D := hrm_D
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hquot1, hquotQ⟩,
        Finset.mem_Icc.mpr ⟨hj1, hj_hi⟩⟩
    · rintro ⟨k, j⟩ hp
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2).1
      exact Sigma.ext (Nat.mul_div_left k hj1) (heq_of_eq rfl)
    · rintro ⟨m, j⟩ hq
      have hj_dvd : j ∣ m := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hq).2).1
      exact Sigma.ext (Nat.div_mul_cancel hj_dvd) (heq_of_eq rfl)
    · rintro ⟨_, _⟩ _; rfl
  rw [hsigma]
  have hmoeb : ∀ m ∈ Finset.Icc 1 Q,
      y_star (r * m) * (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ)) =
        if m = 1 then y_star r else 0 := by
    intro m _
    have hcast : (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ)) =
        ((∑ j ∈ m.divisors, ArithmeticFunction.moebius j : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    split_ifs with hm1
    · subst hm1; simp
    · simp
  rw [Finset.sum_congr rfl hmoeb, Finset.sum_ite_eq' (Finset.Icc 1 Q) 1 (fun _ => y_star r),
    if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩)]

/-- **Unit normalization of `selbergJordanWeight` (`D ≥ 1`, `σ > 0`):**
`selbergJordanWeight D σ 1 = 1` and `selbergJordanWeight D σ d = 0` outside `[1, D]`. -/
theorem selbergJordanWeight_at_one {D : ℕ} (hD : 1 ≤ D) {σ : ℝ} (hσ : 0 < σ) :
    selbergJordanWeight D σ 1 = 1 ∧
    (∀ d : ℕ, (d = 0 ∨ D < d) → selbergJordanWeight D σ d = 0) := by
  have hG_pos : 0 < selbergJordanMass D σ := lt_of_lt_of_le zero_lt_one (one_le_selbergJordanMass hD hσ)
  refine ⟨?_, fun d hd => ?_⟩
  · unfold selbergJordanWeight
    rw [if_pos ⟨le_rfl, hD⟩, Nat.cast_one, Real.one_rpow, Nat.div_one]
    have hc : ∀ k ∈ Finset.Icc 1 D,
        ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius (1 * k) : ℝ)) /
          jordanRpow (2 * σ) (1 * k) =
        ((ArithmeticFunction.moebius k : ℝ) ^ 2) / jordanRpow (2 * σ) k := by
      intro k _; rw [one_mul, sq]
    rw [Finset.sum_congr rfl hc]
    change (1 / selbergJordanMass D σ) * selbergJordanMass D σ = 1
    exact one_div_mul_cancel hG_pos.ne'
  · unfold selbergJordanWeight
    rw [if_neg (by rcases hd with rfl | hgt <;> omega)]

private lemma summable_realZetaSeries {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) ∧
      1 ≤ realZetaSeries s := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)) := by
    refine hbase.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : s ≠ 0)]
    · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n)]
  refine ⟨hsum, ?_⟩
  unfold realZetaSeries
  have h1 : (if (1 : ℕ) = 0 then (0 : ℝ) else ((1 : ℕ) : ℝ) ^ (-s)) ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s) :=
    hsum.le_tsum 1 fun n _ => by split_ifs <;> positivity
  simpa using h1

/-- **Exact Selberg–Jordan diagonalization and Pythagorean global optimality (`σ > 1 / 2`, `D ≥ 1`):**
for every real weight `c : ℕ → ℝ` supported on `[1, D]` with `c(1) = 1`:
1. `selbergDirichletL2Form σ c = realZetaSeries (2 * σ) * ∑_{1 ≤ r ≤ D} J_{2σ}(r) (y_r(c))^2`;
2. `selbergDirichletL2Form σ c - realZetaSeries (2 * σ) / selbergJordanMass D σ =
    realZetaSeries (2 * σ) * ∑_{1 ≤ r ≤ D} J_{2σ}(r) (y_r(c) - μ(r) / (J_{2σ}(r) G_D(2σ)))^2 ≥ 0`;
3. at `c = selbergJordanWeight D σ`, equality holds (`selbergDirichletL2Form σ (selbergJordanWeight D σ) = realZetaSeries (2 * σ) / selbergJordanMass D σ`). -/
theorem selbergDirichletL2_pythagorean_identity
    {D : ℕ} (hD : 1 ≤ D) {σ : ℝ} (hσ : 1 / 2 < σ)
    {c : ℕ → ℝ} (hc_supp : ∀ d : ℕ, (d = 0 ∨ D < d) → c d = 0) (hc1 : c 1 = 1) :
    selbergDirichletL2Form σ c =
      realZetaSeries (2 * σ) *
        ∑ r ∈ Finset.Icc 1 D, jordanRpow (2 * σ) r * (selbergDiagCoord D σ c r) ^ 2 ∧
    selbergDirichletL2Form σ c - realZetaSeries (2 * σ) / selbergJordanMass D σ =
      realZetaSeries (2 * σ) *
        ∑ r ∈ Finset.Icc 1 D,
          jordanRpow (2 * σ) r *
            (selbergDiagCoord D σ c r -
              (ArithmeticFunction.moebius r : ℝ) / (jordanRpow (2 * σ) r * selbergJordanMass D σ)) ^ 2 ∧
    realZetaSeries (2 * σ) / selbergJordanMass D σ ≤ selbergDirichletL2Form σ c ∧
    selbergDirichletL2Form σ (selbergJordanWeight D σ) =
      realZetaSeries (2 * σ) / selbergJordanMass D σ := by
  have h2σ : 1 < 2 * σ := by linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hsum_zeta, h1_le_zeta⟩ := summable_realZetaSeries h2σ
  have hG_ge1 : 1 ≤ selbergJordanMass D σ := one_le_selbergJordanMass hD hσ0
  have hG_pos : 0 < selbergJordanMass D σ := lt_of_lt_of_le zero_lt_one hG_ge1
  -- Diagonalization of `selbergDirichletL2Form σ w` for ANY `w` supported on `[1, D]`.
  have hdiag_any : ∀ (w : ℕ → ℝ), (∀ d : ℕ, (d = 0 ∨ D < d) → w d = 0) →
      selbergDirichletL2Form σ w =
        realZetaSeries (2 * σ) *
          ∑ r ∈ Finset.Icc 1 D, jordanRpow (2 * σ) r * (selbergDiagCoord D σ w r) ^ 2 := by
    intro w hw_supp
    unfold selbergDirichletL2Form
    -- Rewrite `(∑_{d ∣ n} w d)^2` for `n ≥ 1` as `∑_{d₁=1}^D ∑_{d₂=1}^D w(d₁) w(d₂) 1_{lcm(d₁, d₂) ∣ n}`.
    have hdiv_sum : ∀ n : ℕ, n ≠ 0 →
        (∑ d ∈ n.divisors, w d) =
          ∑ d ∈ Finset.Icc 1 D, if d ∣ n then w d else 0 := by
      intro n hn0
      have hfilt : (∑ d ∈ Finset.Icc 1 D, if d ∣ n then w d else 0) =
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ n), w d :=
        (Finset.sum_filter _ _).symm
      rw [hfilt]
      symm
      refine Finset.sum_subset (fun d hd => ?_) (fun d hd hnot => ?_)
      · obtain ⟨_, hd_dvd⟩ := Finset.mem_filter.mp hd
        exact Nat.mem_divisors.mpr ⟨hd_dvd, hn0⟩
      · have hd_dvd := (Nat.mem_divisors.mp hd).1
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)
        have hgt : D < d := by
          by_contra hle
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩, hd_dvd⟩)
        exact hw_supp d (Or.inr hgt)
    have hpt_expand : ∀ n : ℕ,
        (if n = 0 then (0 : ℝ) else (∑ d ∈ n.divisors, w d) ^ 2 * (n : ℝ) ^ (-(2 * σ))) =
          ∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
            w p.1 * w p.2 *
              (if n ≠ 0 ∧ Nat.lcm p.1 p.2 ∣ n then (n : ℝ) ^ (-(2 * σ)) else 0) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [if_neg hn0, hdiv_sum n hn0, sq, Finset.sum_mul_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul]
        symm
        rw [Finset.sum_product]
        symm
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        dsimp only
        by_cases h1 : x ∣ n
        · by_cases h2 : y ∣ n
          · rw [if_pos h1, if_pos h2, if_pos ⟨hn0, Nat.lcm_dvd h1 h2⟩]
          · have hnot : ¬(n ≠ 0 ∧ Nat.lcm x y ∣ n) :=
              fun h => h2 ((Nat.dvd_lcm_right x y).trans h.2)
            rw [if_pos h1, if_neg h2, if_neg hnot]; ring
        · have hnot : ¬(n ≠ 0 ∧ Nat.lcm x y ∣ n) :=
            fun h => h1 ((Nat.dvd_lcm_left x y).trans h.2)
          rw [if_neg h1, if_neg hnot]; ring
    have hlcm_tsum : ∀ L : ℕ, 1 ≤ L →
        Summable (fun n : ℕ => if n ≠ 0 ∧ L ∣ n then (n : ℝ) ^ (-(2 * σ)) else 0) ∧
          (∑' n : ℕ, if n ≠ 0 ∧ L ∣ n then (n : ℝ) ^ (-(2 * σ)) else 0) =
            (L : ℝ) ^ (-(2 * σ)) * realZetaSeries (2 * σ) := by
      intro L hL1
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
      let g_L (n : ℕ) : ℝ := if n ≠ 0 ∧ L ∣ n then (n : ℝ) ^ (-(2 * σ)) else 0
      have hsum_gL : Summable g_L :=
        Summable.of_nonneg_of_le
          (fun n => by dsimp only [g_L]; split_ifs <;> positivity)
          (fun n => by
            dsimp only [g_L]
            by_cases hn0 : n = 0
            · simp [hn0]
            · rw [if_neg hn0]; split_ifs <;> [exact le_rfl; positivity])
          hsum_zeta
      refine ⟨hsum_gL, ?_⟩
      -- Biject `{n | L ∣ n}` with `m : ℕ` via `m ↦ L * m`.
      have hinj : Function.Injective (fun m : ℕ => L * m) := fun a b hab =>
        Nat.eq_of_mul_eq_mul_left hL1 hab
      have htsum_comp :
          (∑' n : ℕ, g_L n) = ∑' m : ℕ, g_L (L * m) := by
        symm
        refine Function.Injective.tsum_eq hinj fun n hn_supp => ?_
        rw [Function.mem_support] at hn_supp
        dsimp only [g_L] at hn_supp
        by_cases hc : n ≠ 0 ∧ L ∣ n
        · obtain ⟨m, rfl⟩ := hc.2
          exact ⟨m, rfl⟩
        · rw [if_neg hc] at hn_supp; exact absurd rfl hn_supp
      rw [htsum_comp]
      have hterm_m : ∀ m : ℕ,
          g_L (L * m) = (L : ℝ) ^ (-(2 * σ)) * (if m = 0 then 0 else (m : ℝ) ^ (-(2 * σ))) := by
        intro m
        dsimp only [g_L]
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · rw [if_pos ⟨mul_ne_zero (by omega) hm0, dvd_mul_right L m⟩, if_neg hm0,
            Nat.cast_mul, Real.mul_rpow hL_pos.le (Nat.cast_nonneg m)]
      simp_rw [hterm_m]
      rw [tsum_mul_left]; rfl
    simp_rw [hpt_expand]
    rw [Summable.tsum_finsetSum fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have hL1 : 1 ≤ Nat.lcm p.1 p.2 :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (Finset.mem_Icc.mp h1).1; omega)
          (by have := (Finset.mem_Icc.mp h2).1; omega))
      exact (hlcm_tsum (Nat.lcm p.1 p.2) hL1).1.mul_left (w p.1 * w p.2)]
    have hpair_eval : ∀ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
        (∑' n : ℕ, w p.1 * w p.2 *
          (if n ≠ 0 ∧ Nat.lcm p.1 p.2 ∣ n then (n : ℝ) ^ (-(2 * σ)) else 0)) =
        realZetaSeries (2 * σ) *
          ∑ r ∈ Finset.Icc 1 D,
            if r ∣ p.1 ∧ r ∣ p.2 then
              jordanRpow (2 * σ) r *
                (w p.1 * (p.1 : ℝ) ^ (-(2 * σ))) * (w p.2 * (p.2 : ℝ) ^ (-(2 * σ)))
            else 0 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      obtain ⟨hd1_lo, hd1_hi⟩ := Finset.mem_Icc.mp hp1
      obtain ⟨hd2_lo, _⟩ := Finset.mem_Icc.mp hp2
      have hL1 : 1 ≤ Nat.lcm p.1 p.2 :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hG1 : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hd1_lo
      have hGD : Nat.gcd p.1 p.2 ≤ D := (Nat.gcd_le_left p.2 hd1_lo).trans hd1_hi
      rw [tsum_mul_left, (hlcm_tsum (Nat.lcm p.1 p.2) hL1).2]
      -- Express `(lcm p.1 p.2)^{-2σ} = (gcd p.1 p.2)^{2σ} * p.1^{-2σ} * p.2^{-2σ}`.
      have hlcm_id :
          ((Nat.lcm p.1 p.2 : ℕ) : ℝ) ^ (-(2 * σ)) =
            ((Nat.gcd p.1 p.2 : ℕ) : ℝ) ^ (2 * σ) *
              (p.1 : ℝ) ^ (-(2 * σ)) * (p.2 : ℝ) ^ (-(2 * σ)) := by
        have hprod_nat : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 :=
          Nat.gcd_mul_lcm p.1 p.2
        have hprod_rpow :
            ((Nat.gcd p.1 p.2 : ℕ) : ℝ) ^ (2 * σ) * ((Nat.lcm p.1 p.2 : ℕ) : ℝ) ^ (2 * σ) =
              (p.1 : ℝ) ^ (2 * σ) * (p.2 : ℝ) ^ (2 * σ) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) ^ (2 * σ)) hprod_nat
        have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hd1_lo
        have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hd2_lo
        have hL_pos : (0 : ℝ) < ((Nat.lcm p.1 p.2 : ℕ) : ℝ) := Nat.cast_pos.mpr hL1
        rw [Real.rpow_neg hL_pos.le, Real.rpow_neg hp1_pos.le, Real.rpow_neg hp2_pos.le]
        have h1ne : ((p.1 : ℝ) ^ (2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hp1_pos _).ne'
        have h2ne : ((p.2 : ℝ) ^ (2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hp2_pos _).ne'
        have hLne : (((Nat.lcm p.1 p.2 : ℕ) : ℝ) ^ (2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
        field_simp [h1ne, h2ne, hLne]
        linarith [hprod_rpow]
      have hgcd_jord :
          ((Nat.gcd p.1 p.2 : ℕ) : ℝ) ^ (2 * σ) =
            ∑ r ∈ Finset.Icc 1 D, if r ∣ p.1 ∧ r ∣ p.2 then jordanRpow (2 * σ) r else 0 := by
        rw [← sum_divisors_jordanRpow hG1 (2 * σ)]
        symm
        rw [← Finset.sum_filter]
        have hset_eq :
            (Finset.Icc 1 D).filter (fun r => r ∣ p.1 ∧ r ∣ p.2) = (Nat.gcd p.1 p.2).divisors := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨_, _⟩, hr1, hr2⟩
            exact ⟨Nat.dvd_gcd hr1 hr2, by omega⟩
          · rintro ⟨hr_g, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hr_g hG1, (Nat.le_of_dvd hG1 hr_g).trans hGD⟩,
              hr_g.trans (Nat.gcd_dvd_left p.1 p.2), hr_g.trans (Nat.gcd_dvd_right p.1 p.2)⟩
        rw [hset_eq]
      rw [hlcm_id, hgcd_jord]
      have hdist :
          w p.1 * w p.2 *
              (((∑ r ∈ Finset.Icc 1 D, if r ∣ p.1 ∧ r ∣ p.2 then jordanRpow (2 * σ) r else 0) *
                  (p.1 : ℝ) ^ (-(2 * σ)) * (p.2 : ℝ) ^ (-(2 * σ))) *
                realZetaSeries (2 * σ)) =
            realZetaSeries (2 * σ) *
              ∑ r ∈ Finset.Icc 1 D,
                if r ∣ p.1 ∧ r ∣ p.2 then
                  jordanRpow (2 * σ) r *
                    (w p.1 * (p.1 : ℝ) ^ (-(2 * σ))) * (w p.2 * (p.2 : ℝ) ^ (-(2 * σ)))
                else 0 := by
        have hrw :
            w p.1 * w p.2 *
              (((∑ r ∈ Finset.Icc 1 D, if r ∣ p.1 ∧ r ∣ p.2 then jordanRpow (2 * σ) r else 0) *
                  (p.1 : ℝ) ^ (-(2 * σ)) * (p.2 : ℝ) ^ (-(2 * σ))) *
                realZetaSeries (2 * σ)) =
            realZetaSeries (2 * σ) *
              ((∑ r ∈ Finset.Icc 1 D, if r ∣ p.1 ∧ r ∣ p.2 then jordanRpow (2 * σ) r else 0) *
                ((w p.1 * (p.1 : ℝ) ^ (-(2 * σ))) * (w p.2 * (p.2 : ℝ) ^ (-(2 * σ))))) := by ring
        rw [hrw, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      exact hdist
    rw [Finset.sum_congr rfl hpair_eval, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    -- Factor the sum over `p ∈ Icc 1 D ×ˢ Icc 1 D` with `r ∣ p.1 ∧ r ∣ p.2` into `(selbergDiagCoord D σ w r)^2`.
    have hsingle :
        (∑ d ∈ Finset.Icc 1 D, if r ∣ d then w d * (d : ℝ) ^ (-(2 * σ)) else 0) =
          selbergDiagCoord D σ w r := by
      rw [← Finset.sum_filter]
      unfold selbergDiagCoord
      refine Finset.sum_nbij' (fun d => d / r) (fun k => r * k) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hd_icc, hr_d⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd_icc
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hr_d) hr1,
          Nat.div_le_div_right hdD⟩
      · intro k hk
        obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
        have hrk_D : r * k ≤ D := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr1).mp hk_hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hk1, hrk_D⟩,
          dvd_mul_right r k⟩
      · intro d hd
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      · intro k _; exact Nat.mul_div_right k hr1
      · intro d hd
        rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
    have hprod_r :
        (∑ p ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
            if r ∣ p.1 ∧ r ∣ p.2 then
              jordanRpow (2 * σ) r *
                (w p.1 * (p.1 : ℝ) ^ (-(2 * σ))) * (w p.2 * (p.2 : ℝ) ^ (-(2 * σ)))
            else 0) =
          jordanRpow (2 * σ) r *
            (∑ d ∈ Finset.Icc 1 D, if r ∣ d then w d * (d : ℝ) ^ (-(2 * σ)) else 0) ^ 2 := by
      rw [Finset.sum_product, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      by_cases h1 : r ∣ x <;> by_cases h2 : r ∣ y <;> simp [h1, h2] <;> ring
    rw [hprod_r, hsingle]
  -- Complete the square using `∑_{1 ≤ r ≤ D} μ(r) y_r(c) = c(1) = 1`.
  have hdiag_c := hdiag_any c hc_supp
  have hlin_c : (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) * selbergDiagCoord D σ c r) = 1 := by
    have hm := (moebius_inversion_on_Icc (D := D)
      (g := fun m => c m * (m : ℝ) ^ (-(2 * σ)))).2 hD
    dsimp only at hm
    change (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) * selbergDiagCoord D σ c r) =
      c 1 * ((1 : ℕ) : ℝ) ^ (-(2 * σ)) at hm
    rw [hm, hc1, Nat.cast_one, Real.one_rpow, mul_one]
  have hsq_expand :
      (∑ r ∈ Finset.Icc 1 D, jordanRpow (2 * σ) r * (selbergDiagCoord D σ c r) ^ 2) -
          1 / selbergJordanMass D σ =
        ∑ r ∈ Finset.Icc 1 D,
          jordanRpow (2 * σ) r *
            (selbergDiagCoord D σ c r -
              (ArithmeticFunction.moebius r : ℝ) / (jordanRpow (2 * σ) r * selbergJordanMass D σ)) ^ 2 := by
    have hpt_sq : ∀ r ∈ Finset.Icc 1 D,
        jordanRpow (2 * σ) r *
            (selbergDiagCoord D σ c r -
              (ArithmeticFunction.moebius r : ℝ) / (jordanRpow (2 * σ) r * selbergJordanMass D σ)) ^ 2 =
          jordanRpow (2 * σ) r * (selbergDiagCoord D σ c r) ^ 2 -
            (2 / selbergJordanMass D σ) * ((ArithmeticFunction.moebius r : ℝ) * selbergDiagCoord D σ c r) +
            (1 / (selbergJordanMass D σ) ^ 2) *
              (((ArithmeticFunction.moebius r : ℝ) ^ 2) / jordanRpow (2 * σ) r) := by
      intro r hr
      have hJ_ne : jordanRpow (2 * σ) r ≠ 0 :=
        (jordanRpow_pos (by linarith) (Finset.mem_Icc.mp hr).1).ne'
      field_simp [hJ_ne, hG_pos.ne']
      ring
    rw [Finset.sum_congr rfl hpt_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hlin_c]
    change _ = (∑ r ∈ Finset.Icc 1 D, jordanRpow (2 * σ) r * selbergDiagCoord D σ c r ^ 2) -
        2 / selbergJordanMass D σ * 1 +
        1 / selbergJordanMass D σ ^ 2 * selbergJordanMass D σ
    have hcancel_G :
        1 / selbergJordanMass D σ ^ 2 * selbergJordanMass D σ =
          1 / selbergJordanMass D σ := by
      field_simp [hG_pos.ne']
    rw [hcancel_G]
    ring
  have hpyth_c :
      selbergDirichletL2Form σ c - realZetaSeries (2 * σ) / selbergJordanMass D σ =
        realZetaSeries (2 * σ) *
          ∑ r ∈ Finset.Icc 1 D,
            jordanRpow (2 * σ) r *
              (selbergDiagCoord D σ c r -
                (ArithmeticFunction.moebius r : ℝ) / (jordanRpow (2 * σ) r * selbergJordanMass D σ)) ^ 2 := by
    rw [hdiag_c, ← hsq_expand]
    ring
  have hmin_c : realZetaSeries (2 * σ) / selbergJordanMass D σ ≤ selbergDirichletL2Form σ c := by
    have hnn : 0 ≤ realZetaSeries (2 * σ) *
        ∑ r ∈ Finset.Icc 1 D,
          jordanRpow (2 * σ) r *
            (selbergDiagCoord D σ c r -
              (ArithmeticFunction.moebius r : ℝ) / (jordanRpow (2 * σ) r * selbergJordanMass D σ)) ^ 2 := by
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun r hr => ?_)
      exact mul_nonneg (jordanRpow_pos (by linarith) (Finset.mem_Icc.mp hr).1).le (sq_nonneg _)
    linarith [hpyth_c, hnn]
  -- Evaluate at `selbergJordanWeight D σ`.
  obtain ⟨hsel1, hsel_supp⟩ := selbergJordanWeight_at_one hD hσ0
  have hdiag_sel := hdiag_any (selbergJordanWeight D σ) hsel_supp
  have hsel_zero_excess :
      (∑ r ∈ Finset.Icc 1 D,
          jordanRpow (2 * σ) r * (selbergDiagCoord D σ (selbergJordanWeight D σ) r) ^ 2) =
        1 / selbergJordanMass D σ := by
    have hc_r : ∀ r ∈ Finset.Icc 1 D,
        jordanRpow (2 * σ) r * (selbergDiagCoord D σ (selbergJordanWeight D σ) r) ^ 2 =
          (1 / (selbergJordanMass D σ) ^ 2) *
            (((ArithmeticFunction.moebius r : ℝ) ^ 2) / jordanRpow (2 * σ) r) := by
      intro r hr
      obtain ⟨hr1, hrD⟩ := Finset.mem_Icc.mp hr
      have hJ_ne : jordanRpow (2 * σ) r ≠ 0 := (jordanRpow_pos (by linarith) hr1).ne'
      rw [selbergDiagCoord_selbergJordanWeight hD hσ0 hr1 hrD]
      field_simp [hJ_ne, hG_pos.ne']
    rw [Finset.sum_congr rfl hc_r, ← Finset.mul_sum]
    change (1 / selbergJordanMass D σ ^ 2) * selbergJordanMass D σ = 1 / selbergJordanMass D σ
    field_simp [hG_pos.ne']
  have hval_sel :
      selbergDirichletL2Form σ (selbergJordanWeight D σ) =
        realZetaSeries (2 * σ) / selbergJordanMass D σ := by
    rw [hdiag_sel, hsel_zero_excess, mul_one_div]
  exact ⟨hdiag_c, hpyth_c, hmin_c, hval_sel⟩


/-! ### Part 3: Squarefree Radical Partition Squeeze and Explicit Power-Rate `L²` Tail Exhaustion -/

/-- Squarefree radical `rad(n) = ∏_{p ∈ n.primeFactors} p` (`rad(0) = 1`). -/
def radNat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

private lemma prod_primes_pos_squarefree_and_primeFactors
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    1 ≤ (∏ p ∈ S, p) ∧ Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.cons_induction with
  | empty =>
    refine ⟨by simp, squarefree_one, Nat.primeFactors_one⟩
  | cons p T hpT ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    obtain ⟨hpos_T, hsq_T, hpf_T⟩ := ih hT
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q hq)).mpr fun heq => hpT (heq ▸ hq)
    rw [Finset.prod_cons]
    refine ⟨Nat.mul_pos hp.pos hpos_T, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq_T⟩
    · rw [hcop.primeFactors_mul, hp.primeFactors, hpf_T, Finset.cons_eq_insert,
        Finset.singleton_union]

private lemma squarefree_dvd_of_primeFactors_subset
    {r m : ℕ} (hr0 : r ≠ 0) (hsq : Squarefree r) (_hm0 : m ≠ 0)
    (hsub : r.primeFactors ⊆ m.primeFactors) : r ∣ m := by
  revert hr0 hsq hsub
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => intro h0; exact absurd rfl h0
  | one => intro _ _ _; exact one_dvd m
  | prime_pow p k hp hk =>
    intro _ hsq_pk hsub_pk
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hdvd : p * p ∣ p ^ k := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk2
        rw [pow_add, sq]; exact dvd_mul_right _ _
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq_pk p hdvd))
    subst hk1
    rw [pow_one] at hsub_pk ⊢
    have hp_mem : p ∈ m.primeFactors := hsub_pk (by rw [hp.primeFactors]; exact Finset.mem_singleton_self p)
    exact Nat.dvd_of_mem_primeFactors hp_mem
  | coprime a b ha hb hcop ih_a ih_b =>
    intro _ hsq_ab hsub_ab
    have hpf_ab := hcop.primeFactors_mul
    rw [hpf_ab] at hsub_ab
    exact hcop.mul_dvd_of_dvd_of_dvd
      (ih_a (by omega) (hsq_ab.squarefree_of_dvd (dvd_mul_right a b))
        (Finset.subset_union_left.trans hsub_ab))
      (ih_b (by omega) (hsq_ab.squarefree_of_dvd (dvd_mul_left b a))
        (Finset.subset_union_right.trans hsub_ab))

private lemma radNat_properties {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ radNat n ∧ Squarefree (radNat n) ∧ (radNat n).primeFactors = n.primeFactors ∧
      radNat n ∣ n ∧ radNat n ≤ n := by
  have hS : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hrad := prod_primes_pos_squarefree_and_primeFactors n.primeFactors hS
  change 1 ≤ radNat n ∧ Squarefree (radNat n) ∧ (radNat n).primeFactors = n.primeFactors at hrad
  obtain ⟨hpos, hsq, hpf⟩ := hrad
  have hdvd : radNat n ∣ n :=
    squarefree_dvd_of_primeFactors_subset (by omega) hsq (by omega) (by rw [hpf])
  exact ⟨hpos, hsq, hpf, hdvd, Nat.le_of_dvd hn hdvd⟩

private lemma radNat_eq_iff_of_squarefree {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hsq_r : Squarefree r) :
    radNat n = r ↔ (∃ m ∈ Nat.factoredNumbers r.primeFactors, n = r * m) := by
  obtain ⟨hrad1, hsq_rad, hpf_rad, _, _⟩ := radNat_properties hn
  constructor
  · intro h_eq
    have hpf_eq : n.primeFactors = r.primeFactors := by rw [← hpf_rad, h_eq]
    have hr_dvd : r ∣ n :=
      squarefree_dvd_of_primeFactors_subset (by omega) hsq_r (by omega) (by rw [hpf_eq])
    refine ⟨n / r, ?_, (Nat.mul_div_cancel' hr_dvd).symm⟩
    have hm0 : n / r ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hr_dvd) hr).ne'
    rw [Nat.mem_factoredNumbers]
    refine ⟨hm0, fun p hp => ?_⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_dvd_m : p ∣ n / r := Nat.dvd_of_mem_primeFactorsList hp
    have hp_dvd_n : p ∣ n := hp_dvd_m.trans (Nat.div_dvd_of_dvd hr_dvd)
    exact hpf_eq ▸ Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, by omega⟩
  · rintro ⟨m, hm_fac, rfl⟩
    rw [Nat.mem_factoredNumbers] at hm_fac
    have hpf_rm : (r * m).primeFactors = r.primeFactors := by
      rw [Nat.primeFactors_mul (by omega) hm_fac.1, Finset.union_eq_left]
      intro p hp
      exact hm_fac.2 p (Nat.mem_primeFactorsList hm_fac.1 |>.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩)
    have hpf_rad_rm : (radNat (r * m)).primeFactors = r.primeFactors := by
      rw [(radNat_properties (Nat.mul_pos hr (Nat.pos_of_ne_zero hm_fac.1))).2.2.1, hpf_rm]
    have hd1 : radNat (r * m) ∣ r :=
      squarefree_dvd_of_primeFactors_subset
        (by have := (radNat_properties (Nat.mul_pos hr (Nat.pos_of_ne_zero hm_fac.1))).1; omega)
        (radNat_properties (Nat.mul_pos hr (Nat.pos_of_ne_zero hm_fac.1))).2.1
        (by omega) (by rw [hpf_rad_rm])
    have hd2 : r ∣ radNat (r * m) :=
      squarefree_dvd_of_primeFactors_subset (by omega) hsq_r
        (by have := (radNat_properties (Nat.mul_pos hr (Nat.pos_of_ne_zero hm_fac.1))).1; omega)
        (by rw [hpf_rad_rm])
    exact Nat.dvd_antisymm hd1 hd2

private lemma rpow_eq_prod_primeFactors_of_squarefree (a : ℝ) {r : ℕ} (hr0 : r ≠ 0) (hsq : Squarefree r) :
    (r : ℝ) ^ a = ∏ p ∈ r.primeFactors, (p : ℝ) ^ a := by
  have hS : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨hpos_P, hsq_P, hpf_P⟩ := prod_primes_pos_squarefree_and_primeFactors r.primeFactors hS
  have hd1 : (∏ p ∈ r.primeFactors, p) ∣ r :=
    squarefree_dvd_of_primeFactors_subset (by omega) hsq_P hr0 (by rw [hpf_P])
  have hd2 : r ∣ (∏ p ∈ r.primeFactors, p) :=
    squarefree_dvd_of_primeFactors_subset hr0 hsq (by omega) (by rw [hpf_P])
  have hr_eq : r = ∏ p ∈ r.primeFactors, p := (Nat.dvd_antisymm hd1 hd2).symm
  conv_lhs => rw [hr_eq]
  clear hr_eq hd1 hd2 hpos_P hsq_P hpf_P hr0 hsq hS
  induction r.primeFactors using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]

private lemma tsum_radNat_fiber_eq_inv_jordanRpow
    {σ : ℝ} (hσ : 1 / 2 < σ) {r : ℕ} (hr : 1 ≤ r) (hsq : Squarefree r) :
    (∑' n : ℕ, if 1 ≤ n ∧ radNat n = r then (n : ℝ) ^ (-(2 * σ)) else 0) =
      1 / jordanRpow (2 * σ) r := by
  have h2σ : 1 < 2 * σ := by linarith
  -- Apply `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum` to `F m = m^{-2σ}` on `r.primeFactors`.
  let F : ℕ → ℝ := fun m => (m : ℝ) ^ (-(2 * σ))
  have hF1 : F 1 = 1 := by simp [F]
  have hF_mul : ∀ {a b : ℕ}, a.Coprime b → F (a * b) = F a * F b := by
    intro a b _
    dsimp only [F]
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  have hF_loc : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖F (p ^ k)‖) := by
    intro p hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hq_nn : 0 ≤ (p : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hq_lt1 : (p : ℝ) ^ (-(2 * σ)) < 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg p)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 (by linarith))
    refine (summable_geometric_of_lt_one hq_nn hq_lt1).congr fun k => ?_
    dsimp only [F]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Nat.cast_pow,
      ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm (k : ℝ),
      Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hhas := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := F) hF1 hF_mul hF_loc r.primeFactors).2
  have hfilt_eq : r.primeFactors.filter Nat.Prime = r.primeFactors :=
    Finset.filter_eq_self.mpr fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hfilt_eq] at hhas
  -- Reindex `{n | 1 ≤ n ∧ radNat n = r}` by `m ∈ Nat.factoredNumbers r.primeFactors` via `m ↦ r * m`.
  have hinj : Function.Injective (fun m : ↥(Nat.factoredNumbers r.primeFactors) => r * m.1) := by
    intro a b hab
    ext
    exact Nat.eq_of_mul_eq_mul_left hr hab
  let g_r (n : ℕ) : ℝ := if 1 ≤ n ∧ radNat n = r then (n : ℝ) ^ (-(2 * σ)) else 0
  have htsum_bij : (∑' n : ℕ, g_r n) =
      ∑' m : ↥(Nat.factoredNumbers r.primeFactors), g_r (r * m.1) := by
    symm
    refine Function.Injective.tsum_eq hinj fun n hn_supp => ?_
    rw [Function.mem_support] at hn_supp
    dsimp only [g_r] at hn_supp
    by_cases hc : 1 ≤ n ∧ radNat n = r
    · obtain ⟨m, hm_mem, rfl⟩ := (radNat_eq_iff_of_squarefree hc.1 hr hsq).mp hc.2
      exact ⟨⟨m, hm_mem⟩, rfl⟩
    · rw [if_neg hc] at hn_supp; exact absurd rfl hn_supp
  have hterm_rm : ∀ m : ↥(Nat.factoredNumbers r.primeFactors),
      g_r (r * m.1) = (r : ℝ) ^ (-(2 * σ)) * F m.1 := by
    intro m
    have hm0 : m.1 ≠ 0 := (Nat.mem_factoredNumbers.mp m.2).1
    have hrm1 : 1 ≤ r * m.1 := Nat.mul_pos hr (Nat.pos_of_ne_zero hm0)
    have hrad_rm : radNat (r * m.1) = r :=
      (radNat_eq_iff_of_squarefree hrm1 hr hsq).mpr ⟨m.1, m.2, rfl⟩
    dsimp only [g_r, F]
    rw [if_pos ⟨hrm1, hrad_rm⟩, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg r) (Nat.cast_nonneg m.1)]
  change (∑' n : ℕ, g_r n) = _
  rw [htsum_bij]
  simp_rw [hterm_rm]
  rw [tsum_mul_left, hhas.tsum_eq,
    rpow_eq_prod_primeFactors_of_squarefree (-(2 * σ)) (by omega) hsq,
    jordanRpow_eq_prod_of_squarefree (2 * σ) (by omega) hsq,
    ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpa_gt1 : (1 : ℝ) < (p : ℝ) ^ (2 * σ) := Real.one_lt_rpow hp_gt1 (by linarith)
  have hq_nn : 0 ≤ (p : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg hp_pos.le _
  have hq_lt1 : (p : ℝ) ^ (-(2 * σ)) < 1 := by
    rw [Real.rpow_neg hp_pos.le]; exact inv_lt_one_of_one_lt₀ hpa_gt1
  have hgeom_eq : (∑' k : ℕ, F (p ^ k)) = (1 - (p : ℝ) ^ (-(2 * σ)))⁻¹ := by
    have hc : (fun k : ℕ => F (p ^ k)) = fun k : ℕ => ((p : ℝ) ^ (-(2 * σ))) ^ k := by
      ext k; dsimp only [F]
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le, mul_comm (k : ℝ),
        Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    rw [hc, tsum_geometric_of_lt_one hq_nn hq_lt1]
  rw [hgeom_eq, Real.rpow_neg hp_pos.le]
  have hpa_ne : (p : ℝ) ^ (2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
  have hsub1_ne : (p : ℝ) ^ (2 * σ) - 1 ≠ 0 := by linarith
  have hsub2_ne : 1 - ((p : ℝ) ^ (2 * σ))⁻¹ ≠ 0 := by
    intro h0
    have : ((p : ℝ) ^ (2 * σ))⁻¹ = 1 := by linarith
    have : (p : ℝ) ^ (2 * σ) = 1 := inv_eq_one.mp this
    linarith
  field_simp [hpa_ne, hsub1_ne, hsub2_ne]

/-- **Unconditional radical squeeze for `selbergJordanMass D σ` (`σ > 1 / 2`, `D ≥ 1`):**
for **every** `σ > 1 / 2` (independently of `zeroReSup`),
`∑_{1 ≤ n ≤ D} n^{-2σ} ≤ selbergJordanMass D σ ≤ realZetaSeries (2 * σ)`. -/
theorem selbergJordanMass_radical_squeeze
    {D : ℕ} (_hD : 1 ≤ D) {σ : ℝ} (hσ : 1 / 2 < σ) :
    (∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ))) ≤ selbergJordanMass D σ ∧
    selbergJordanMass D σ ≤ realZetaSeries (2 * σ) := by
  obtain ⟨hsum_zeta, _⟩ := summable_realZetaSeries (by linarith : 1 < 2 * σ)
  -- Identify `selbergJordanMass D σ = ∑' n : ℕ, if 1 ≤ n ∧ radNat n ≤ D then n^{-2σ} else 0`.
  let S_sq : Finset ℕ := (Finset.Icc 1 D).filter Squarefree
  have hmass_sq :
      selbergJordanMass D σ = ∑ r ∈ S_sq, 1 / jordanRpow (2 * σ) r := by
    unfold selbergJordanMass
    rw [← Finset.sum_subset (Finset.filter_subset Squarefree (Finset.Icc 1 D))]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hsq : Squarefree r := (Finset.mem_filter.mp hr).2
      have hmu_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        have habs : |ArithmeticFunction.moebius r| = 1 :=
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
        have hcast : |(ArithmeticFunction.moebius r : ℝ)| = 1 := by exact_mod_cast habs
        nlinarith [sq_abs (ArithmeticFunction.moebius r : ℝ)]
      rw [hmu_sq]
    · intro r _ hnot
      rw [Finset.mem_filter] at hnot
      have hnot_sq : ¬ Squarefree r := fun h => hnot ⟨by assumption, h⟩
      have hmu0 : ArithmeticFunction.moebius r = 0 := by
        by_contra hne
        exact hnot_sq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
      simp [hmu0]
  have hsum_fib : ∀ r ∈ S_sq,
      Summable (fun n : ℕ => if 1 ≤ n ∧ radNat n = r then (n : ℝ) ^ (-(2 * σ)) else 0) := by
    intro r _
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hsum_zeta
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]; split_ifs <;> [exact le_rfl; positivity]
  have hmass_tsum :
      selbergJordanMass D σ =
        ∑' n : ℕ, if 1 ≤ n ∧ radNat n ≤ D then (n : ℝ) ^ (-(2 * σ)) else 0 := by
    rw [hmass_sq]
    have hc : ∀ r ∈ S_sq,
        1 / jordanRpow (2 * σ) r =
          ∑' n : ℕ, if 1 ≤ n ∧ radNat n = r then (n : ℝ) ^ (-(2 * σ)) else 0 := by
      intro r hr
      obtain ⟨h_icc, hsq⟩ := Finset.mem_filter.mp hr
      exact (tsum_radNat_fiber_eq_inv_jordanRpow hσ (Finset.mem_Icc.mp h_icc).1 hsq).symm
    rw [Finset.sum_congr rfl hc, ← Summable.tsum_finsetSum hsum_fib]
    congr 1; ext n
    by_cases hn1 : 1 ≤ n
    · obtain ⟨hrad1, hsq_rad, _, _, _⟩ := radNat_properties hn1
      have hpt :
          (∑ r ∈ S_sq, if 1 ≤ n ∧ radNat n = r then (n : ℝ) ^ (-(2 * σ)) else 0) =
            if radNat n ∈ S_sq then (n : ℝ) ^ (-(2 * σ)) else 0 := by
        simp only [hn1, true_and, Finset.sum_ite_eq S_sq (radNat n) (fun _ => (n : ℝ) ^ (-(2 * σ)))]
      rw [hpt]
      have hmem_iff : radNat n ∈ S_sq ↔ radNat n ≤ D := by
        dsimp only [S_sq]
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun h => h.1.2, fun h => ⟨⟨hrad1, h⟩, hsq_rad⟩⟩
      by_cases hleD : radNat n ≤ D
      · rw [if_pos (hmem_iff.mpr hleD), if_pos ⟨hn1, hleD⟩]
      · rw [if_neg (fun hm => hleD (hmem_iff.mp hm)), if_neg (fun hc' => hleD hc'.2)]
    · simp [hn1]
  have hsum_radD :
      Summable (fun n : ℕ => if 1 ≤ n ∧ radNat n ≤ D then (n : ℝ) ^ (-(2 * σ)) else 0) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hsum_zeta
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]; split_ifs <;> [exact le_rfl; positivity]
  rw [hmass_tsum]
  refine ⟨?_, ?_⟩
  · -- Lower bound: every `n ∈ Icc 1 D` satisfies `radNat n ≤ n ≤ D`.
    have hfin :
        (∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ))) =
          ∑ n ∈ Finset.Icc 1 D, (if 1 ≤ n ∧ radNat n ≤ D then (n : ℝ) ^ (-(2 * σ)) else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hn
      rw [if_pos ⟨hn1, (radNat_properties hn1).2.2.2.2.trans hnD⟩]
    rw [hfin]
    exact hsum_radD.sum_le_tsum (Finset.Icc 1 D) (fun n _ => by split_ifs <;> positivity)
  · -- Upper bound: `if 1 ≤ n ∧ radNat n ≤ D then n^{-2σ} else 0 ≤ if n = 0 then 0 else n^{-2σ}`.
    refine hsum_radD.tsum_le_tsum (fun n => ?_) hsum_zeta
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]; split_ifs <;> [exact le_rfl; positivity]

/-- **Unconditional power-rate `L²` tail exhaustion across ALL `σ > 1 / 2`:**
for every `σ > 1 / 2` (even if `σ < zeroReSup`) and every `D ≥ 1`:
1. `selbergDirichletL2Tail σ (selbergJordanWeight D σ) = realZetaSeries (2 * σ) / selbergJordanMass D σ - 1`;
2. `0 ≤ selbergDirichletL2Tail σ (selbergJordanWeight D σ) ≤ (D : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)`;
3. `Tendsto (fun D : ℕ => selbergDirichletL2Tail σ (selbergJordanWeight D σ)) atTop (𝓝 0)`. -/
theorem selbergDirichletL2Tail_le_rpow_and_tendsto_zero {σ : ℝ} (hσ : 1 / 2 < σ) :
    (∀ D : ℕ, 1 ≤ D →
      selbergDirichletL2Tail σ (selbergJordanWeight D σ) =
        realZetaSeries (2 * σ) / selbergJordanMass D σ - 1 ∧
      0 ≤ selbergDirichletL2Tail σ (selbergJordanWeight D σ) ∧
      selbergDirichletL2Tail σ (selbergJordanWeight D σ) ≤
        (D : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1)) ∧
    Tendsto (fun D : ℕ => selbergDirichletL2Tail σ (selbergJordanWeight D σ)) atTop (𝓝 0) := by
  have h2σ : 1 < 2 * σ := by linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hsum_zeta, _⟩ := summable_realZetaSeries h2σ
  have hfor_D : ∀ D : ℕ, 1 ≤ D →
      selbergDirichletL2Tail σ (selbergJordanWeight D σ) =
        realZetaSeries (2 * σ) / selbergJordanMass D σ - 1 ∧
      0 ≤ selbergDirichletL2Tail σ (selbergJordanWeight D σ) ∧
      selbergDirichletL2Tail σ (selbergJordanWeight D σ) ≤
        (D : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
    intro D hD
    obtain ⟨hsel1, hsel_supp⟩ := selbergJordanWeight_at_one hD hσ0
    have hpyth := selbergDirichletL2_pythagorean_identity hD hσ hsel_supp hsel1
    -- Split `selbergDirichletL2Form = 1 + selbergDirichletL2Tail`.
    let f_full (n : ℕ) : ℝ :=
      if n = 0 then 0 else (∑ d ∈ n.divisors, selbergJordanWeight D σ d) ^ 2 * (n : ℝ) ^ (-(2 * σ))
    let f_tail (n : ℕ) : ℝ :=
      if n ≤ 1 then 0 else (∑ d ∈ n.divisors, selbergJordanWeight D σ d) ^ 2 * (n : ℝ) ^ (-(2 * σ))
    have hsum_full : Summable f_full := by
      set B_w : ℝ := ∑ d ∈ Finset.Icc 1 D, |selbergJordanWeight D σ d|
      refine Summable.of_nonneg_of_le
        (fun n => by dsimp only [f_full]; split_ifs <;> positivity)
        (fun n => ?_) (hsum_zeta.mul_left (B_w ^ 2))
      dsimp only [f_full]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [if_neg hn0, if_neg hn0]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        have habs_le : |∑ d ∈ n.divisors, selbergJordanWeight D σ d| ≤ B_w := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hfilt : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ n), |selbergJordanWeight D σ d|) =
              ∑ d ∈ n.divisors, |selbergJordanWeight D σ d| := by
            refine Finset.sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn0⟩)
              fun d hd hnot => ?_
            have hd_dvd := (Nat.mem_divisors.mp hd).1
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)
            have hgt : D < d := by
              by_contra hle
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩, hd_dvd⟩)
            rw [hsel_supp d (Or.inr hgt), abs_zero]
          rw [← hfilt]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
        exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs_le 2)
    have hsum_tail : Summable f_tail :=
      Summable.of_nonneg_of_le (fun n => by dsimp only [f_tail]; split_ifs <;> positivity)
        (fun n => by
          dsimp only [f_tail, f_full]
          by_cases hn1 : n ≤ 1
          · rw [if_pos hn1]; split_ifs <;> positivity
          · rw [if_neg hn1, if_neg (by omega)])
        hsum_full
    have hfull_eq_add : selbergDirichletL2Form σ (selbergJordanWeight D σ) =
        1 + selbergDirichletL2Tail σ (selbergJordanWeight D σ) := by
      let f_head (n : ℕ) : ℝ := if n = 1 then 1 else 0
      have hsum_head : Summable f_head := summable_of_ne_finset_zero (s := {1}) fun n hn => by
        dsimp only [f_head]; rw [if_neg (by simpa using hn)]
      have hpt_add : ∀ n : ℕ, f_full n = f_head n + f_tail n := by
        intro n
        dsimp only [f_full, f_head, f_tail]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        rcases eq_or_ne n 1 with rfl | hn1
        · simp [hsel1]
        · rw [if_neg hn0, if_neg hn1, if_neg (by omega), zero_add]
      change (∑' n : ℕ, f_full n) = 1 + ∑' n : ℕ, f_tail n
      simp_rw [hpt_add]
      rw [hsum_head.tsum_add hsum_tail]
      congr 1
      rw [tsum_eq_single 1 (fun n hn => by dsimp only [f_head]; rw [if_neg hn])]
      simp [f_head]
    have htail_id :
        selbergDirichletL2Tail σ (selbergJordanWeight D σ) =
          realZetaSeries (2 * σ) / selbergJordanMass D σ - 1 := by
      linarith [hpyth.2.2.2, hfull_eq_add]
    have htail_nn : 0 ≤ selbergDirichletL2Tail σ (selbergJordanWeight D σ) := by
      unfold selbergDirichletL2Tail
      exact tsum_nonneg fun n => by split_ifs <;> positivity
    obtain ⟨hsq_lo, hsq_hi⟩ := selbergJordanMass_radical_squeeze hD hσ
    have hG_ge1 : 1 ≤ selbergJordanMass D σ := one_le_selbergJordanMass hD hσ0
    have hG_pos : 0 < selbergJordanMass D σ := lt_of_lt_of_le zero_lt_one hG_ge1
    -- Bound `(realZetaSeries (2σ) - G_D(2σ)) / G_D(2σ) ≤ realZetaSeries (2σ) - ∑_{1 ≤ n ≤ D} n^{-2σ} ≤ D^{1 - 2σ} / (2σ - 1)`.
    have hdiv_le_diff :
        realZetaSeries (2 * σ) / selbergJordanMass D σ - 1 ≤
          realZetaSeries (2 * σ) - ∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ)) := by
      have h1 : realZetaSeries (2 * σ) / selbergJordanMass D σ - 1 =
          (realZetaSeries (2 * σ) - selbergJordanMass D σ) / selbergJordanMass D σ := by
        field_simp [hG_pos.ne']
      rw [h1]
      exact (div_le_self (by linarith) hG_ge1).trans (by linarith)
    -- Bound the p-series tail `realZetaSeries (2σ) - ∑_{1 ≤ n ≤ D} n^{-2σ}` by integral comparison.
    have hzeta_tail :
        realZetaSeries (2 * σ) - (∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ))) ≤
          (D : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      -- Partial sums over `range (D + 1 + K)` minus `Icc 1 D` equal `Ico (D + 1) (D + 1 + K)`.
      have hfin_tail : ∀ K : ℕ,
          (∑ n ∈ Finset.range (D + 1 + K), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 * σ)))) -
            (∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ))) ≤
          (D : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
        intro K
        have hrange_split :
            (∑ n ∈ Finset.range (D + 1 + K), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 * σ)))) -
              (∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ))) =
            ∑ n ∈ Finset.Ico (D + 1) (D + 1 + K), (n : ℝ) ^ (-(2 * σ)) := by
          have hu1 : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
            ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          have hu2 : Finset.range (D + 1 + K) =
              Finset.range (D + 1) ∪ Finset.Ico (D + 1) (D + 1 + K) := by
            ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hd2 : Disjoint (Finset.range (D + 1)) (Finset.Ico (D + 1) (D + 1 + K)) := by
            rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_range] at a; rw [Finset.mem_Ico] at b; omega
          rw [hu2, Finset.sum_union hd2, hu1, Finset.sum_insert (by simp [Finset.mem_Icc]),
            if_pos rfl, zero_add]
          have hc1 : ∀ n ∈ Finset.Icc 1 D,
              (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 * σ))) = (n : ℝ) ^ (-(2 * σ)) :=
            fun n hn => if_neg (by have := (Finset.mem_Icc.mp hn).1; omega)
          have hc2 : ∀ n ∈ Finset.Ico (D + 1) (D + 1 + K),
              (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 * σ))) = (n : ℝ) ^ (-(2 * σ)) :=
            fun n hn => if_neg (by have := (Finset.mem_Ico.mp hn).1; omega)
          rw [Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2, add_sub_cancel_left]
        rw [hrange_split]
        rcases eq_or_ne K 0 with rfl | hK0
        · rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
          exact div_nonneg (Real.rpow_nonneg hD_pos.le _) (by linarith)
        · have hstep : ∀ n ∈ Finset.Ico (D + 1) (D + 1 + K),
              (n : ℝ) ^ (-(2 * σ)) ≤ ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-(2 * σ)) := by
            intro n hn
            have hn_lo : D + 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
            have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ))) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hn1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_n
            have hm := intervalIntegral.integral_mono_on hle_n
              (intervalIntegrable_const (c := (n : ℝ) ^ (-(2 * σ)))) hint fun u hu =>
                Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hu.1) hu.2 (by linarith)
            simpa only [intervalIntegral.integral_const,
              show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
              one_smul] using hm
          have hadj : ∀ m : ℕ,
              (∑ n ∈ Finset.Ico (D + 1) (D + 1 + m),
                ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-(2 * σ))) =
              ∫ u in (D : ℝ)..((D + m : ℕ) : ℝ), u ^ (-(2 * σ)) := by
            intro m
            induction m with
            | zero =>
              simp
            | succ m ih =>
              rw [show D + 1 + (m + 1) = (D + 1 + m) + 1 by omega,
                Finset.sum_Ico_succ_top (by omega), ih]
              have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ))) volume
                  (D : ℝ) ((D + m : ℕ) : ℝ) :=
                (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                  Or.inl (by linarith only [hD_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
                  (by exact_mod_cast (Nat.le_add_right D m))
              have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ))) volume
                  ((D + m : ℕ) : ℝ) ((D + m + 1 : ℕ) : ℝ) :=
                (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                  Or.inl (by have : (0 : ℝ) < ((D + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                             linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
                  (by exact_mod_cast (Nat.le_succ _))
              rw [show (D + 1 + m - 1 : ℕ) = D + m by omega,
                show (D + 1 + m : ℕ) = D + m + 1 by omega,
                show (D + (m + 1) : ℕ) = D + m + 1 by omega]
              exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          have hle_DK : (D : ℝ) ≤ ((D + K : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right D K)
          have hint_tot : (∫ u in (D : ℝ)..((D + K : ℕ) : ℝ), u ^ (-(2 * σ))) ≤
              (D : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
            have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1 - 2 * σ) - 1)) volume
                (D : ℝ) ((D + K : ℕ) : ℝ) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hD_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_DK
            have hd : ∀ u ∈ Set.uIcc (D : ℝ) ((D + K : ℕ) : ℝ),
                HasDerivAt (fun y : ℝ => y ^ (1 - 2 * σ) / (1 - 2 * σ)) (u ^ ((1 - 2 * σ) - 1)) u := by
              intro u hu; rw [Set.uIcc_of_le hle_DK] at hu
              have hu0 : 0 < u := lt_of_lt_of_le hD_pos hu.1
              exact ((Real.hasDerivAt_rpow_const (p := 1 - 2 * σ) (Or.inl hu0.ne')).div_const
                (1 - 2 * σ)).congr_deriv (mul_div_cancel_left₀ _ (by linarith))
            rw [show (-(2 * σ) : ℝ) = (1 - 2 * σ) - 1 by ring,
              intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
            have htop_nonpos : (((D + K : ℕ) : ℝ)) ^ (1 - 2 * σ) / (1 - 2 * σ) ≤ 0 :=
              div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
            have hbot_eq : -((D : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ)) =
                (D : ℝ) ^ (1 - 2 * σ) / (2 * σ - 1) := by
              have hd1 : (1 : ℝ) - 2 * σ ≠ 0 := by linarith
              have hd2 : 2 * σ - 1 ≠ 0 := by linarith
              field_simp [hd1, hd2]; try ring
            linarith
          exact (Finset.sum_le_sum hstep).trans ((hadj K).le.trans hint_tot)
      have hlim_range :
          Tendsto (fun K : ℕ =>
            (∑ n ∈ Finset.range (D + 1 + K), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 * σ)))) -
              (∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ))))
            atTop (𝓝 (realZetaSeries (2 * σ) - ∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-(2 * σ)))) := by
        have hcomp :
            Tendsto (fun K : ℕ =>
              ∑ n ∈ Finset.range (K + (D + 1)), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 * σ))))
              atTop (𝓝 (realZetaSeries (2 * σ))) :=
          hsum_zeta.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat (D + 1))
        have hcomp' :
            Tendsto (fun K : ℕ =>
              ∑ n ∈ Finset.range (D + 1 + K), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 * σ))))
              atTop (𝓝 (realZetaSeries (2 * σ))) :=
          hcomp.congr fun K => by rw [Nat.add_comm K (D + 1)]
        exact hcomp'.sub_const _
      exact le_of_tendsto' hlim_range hfin_tail
    exact ⟨htail_id, htail_nn, htail_id.le.trans (hdiv_le_diff.trans hzeta_tail)⟩
  refine ⟨hfor_D, ?_⟩
  have hmaj : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(2 * σ - 1)) / (2 * σ - 1)) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * σ - 1)).comp
      tendsto_natCast_atTop_atTop).div_const (2 * σ - 1)
    rwa [zero_div] at h0
  refine squeeze_zero'
    (by filter_upwards [eventually_ge_atTop 1] with D hD; exact (hfor_D D hD).2.1)
    (by filter_upwards [eventually_ge_atTop 1] with D hD
        simpa only [show -(2 * σ - 1) = 1 - 2 * σ by ring] using (hfor_D D hD).2.2)
    hmaj


/-! ### Part 4: Finite Jordan–Selberg Linear Duality and the `L²`-vs.-Linear `IsRuler` Dichotomy -/

/-- Prime damping factor `f_σ(p) = (1 + p^{-σ})⁻¹` arising from `J_σ(p) / J_{2σ}(p) = (p^σ + 1)⁻¹`. -/
def selbergPrimeDamping (σ : ℝ) (p : ℕ) : ℝ :=
  (1 + (p : ℝ) ^ (-σ))⁻¹

/-- Real-axis boundedness width reading for `selbergJordanLinearEval D σ` across `σ ∈ (1 / 2 + β, 1)`. -/
def SelbergJordanLinearBoundedReading (β : ℝ) : Prop :=
  ∀ σ : ℝ, 1 / 2 + β < σ → σ < 1 →
    BddAbove (Set.range (fun D : ℕ => |selbergJordanLinearEval D σ|))

/-- **Exact finite Jordan–Selberg linear duality formula (`D ≥ 1`, `σ > 0`):**
`∑_{1 ≤ d ≤ D} λ_{D, σ}(d) d^{-σ} = G_D(2σ)⁻¹ ∑_{1 ≤ r ≤ D} μ(r) / ∏_{p ∈ r.primeFactors} (p^σ + 1) = G_D(2σ)⁻¹ ∑_{1 ≤ r ≤ D} r^{-σ} dampedMobius (selbergPrimeDamping σ) r`. -/
theorem sum_selbergJordanWeight_rpow_neg_eq
    {D : ℕ} (_hD : 1 ≤ D) {σ : ℝ} (hσ : 0 < σ) :
    selbergJordanLinearEval D σ =
      (1 / selbergJordanMass D σ) *
        (∑ r ∈ Finset.Icc 1 D,
          (ArithmeticFunction.moebius r : ℝ) / ∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ + 1)) ∧
    selbergJordanLinearEval D σ =
      (1 / selbergJordanMass D σ) *
        (∑ r ∈ Finset.Icc 1 D,
          (r : ℝ) ^ (-σ) *
            _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) r) := by
  -- Expand `selbergJordanLinearEval D σ` and group by `r = d * k ∈ [1, D]`.
  have hstep1 :
      selbergJordanLinearEval D σ =
        (1 / selbergJordanMass D σ) *
          ∑ r ∈ Finset.Icc 1 D,
            ((ArithmeticFunction.moebius r : ℝ) / jordanRpow (2 * σ) r) * jordanRpow σ r := by
    unfold selbergJordanLinearEval
    have hc_d : ∀ d ∈ Finset.Icc 1 D,
        selbergJordanWeight D σ d * (d : ℝ) ^ (-σ) =
          (1 / selbergJordanMass D σ) *
            ∑ k ∈ Finset.Icc 1 (D / d),
              (d : ℝ) ^ σ * (ArithmeticFunction.moebius k : ℝ) *
                ((ArithmeticFunction.moebius (d * k) : ℝ) / jordanRpow (2 * σ) (d * k)) := by
      intro d hd
      obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      unfold selbergJordanWeight
      rw [if_pos ⟨hd1, hdD⟩]
      have hpow : (d : ℝ) ^ (2 * σ) * (d : ℝ) ^ (-σ) = (d : ℝ) ^ σ := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      calc ((d : ℝ) ^ (2 * σ) / selbergJordanMass D σ) *
              (∑ k ∈ Finset.Icc 1 (D / d),
                ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius (d * k) : ℝ)) /
                  jordanRpow (2 * σ) (d * k)) * (d : ℝ) ^ (-σ)
          = (1 / selbergJordanMass D σ) *
              (((d : ℝ) ^ (2 * σ) * (d : ℝ) ^ (-σ)) *
                ∑ k ∈ Finset.Icc 1 (D / d),
                  ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius (d * k) : ℝ)) /
                    jordanRpow (2 * σ) (d * k)) := by ring
        _ = (1 / selbergJordanMass D σ) *
              ∑ k ∈ Finset.Icc 1 (D / d),
                (d : ℝ) ^ σ * (ArithmeticFunction.moebius k : ℝ) *
                  ((ArithmeticFunction.moebius (d * k) : ℝ) / jordanRpow (2 * σ) (d * k)) := by
            rw [hpow, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl hc_d, ← Finset.mul_sum]
    congr 1
    -- Biject `(d, k)` (`1 ≤ d ≤ D`, `1 ≤ k ≤ D / d`) with `(r, d)` (`1 ≤ r ≤ D`, `d ∈ r.divisors`).
    have hlhs :
        (∑ d ∈ Finset.Icc 1 D,
            ∑ k ∈ Finset.Icc 1 (D / d),
              (d : ℝ) ^ σ * (ArithmeticFunction.moebius k : ℝ) *
                ((ArithmeticFunction.moebius (d * k) : ℝ) / jordanRpow (2 * σ) (d * k))) =
          ∑ p ∈ (Finset.Icc 1 D).sigma (fun d => Finset.Icc 1 (D / d)),
            (p.1 : ℝ) ^ σ * (ArithmeticFunction.moebius p.2 : ℝ) *
              ((ArithmeticFunction.moebius (p.1 * p.2) : ℝ) / jordanRpow (2 * σ) (p.1 * p.2)) := by
      rw [Finset.sum_sigma]
    have hrhs :
        (∑ r ∈ Finset.Icc 1 D,
            ((ArithmeticFunction.moebius r : ℝ) / jordanRpow (2 * σ) r) * jordanRpow σ r) =
          ∑ q ∈ (Finset.Icc 1 D).sigma (fun r => r.divisors),
            (q.2 : ℝ) ^ σ * (ArithmeticFunction.moebius (q.1 / q.2) : ℝ) *
              ((ArithmeticFunction.moebius q.1 : ℝ) / jordanRpow (2 * σ) q.1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hj_eq : jordanRpow σ r =
          ∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) * (d : ℝ) ^ σ := by
        unfold jordanRpow
        rw [mul_comm, ArithmeticFunction.mul_apply]
        simp_rw [ArithmeticFunction.intCoe_apply]
        rw [Nat.sum_divisorsAntidiagonal (fun d k => powAF σ d * (ArithmeticFunction.moebius k : ℝ))]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hr1
        change (if d = 0 then 0 else (d : ℝ) ^ σ) * (ArithmeticFunction.moebius (r / d) : ℝ) = _
        rw [if_neg (by omega), mul_comm]
      rw [hj_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hp
      obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
      have hdk_D : d * k ≤ D := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hk_hi
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hk1, hdk_D⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right d k, Nat.ne_zero_of_lt (Nat.mul_pos hd1 hk1)⟩⟩
    · rintro ⟨r, d⟩ hq
      obtain ⟨hr, hd_div⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hr1, hrD⟩ := Finset.mem_Icc.mp hr
      have hd_dvd : d ∣ r := (Nat.mem_divisors.mp hd_div).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hr1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hr1 hd_dvd).trans hrD⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 hd_dvd) hd1, Nat.div_le_div_right hrD⟩⟩
    · rintro ⟨d, k⟩ hp
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right k hd1))
    · rintro ⟨r, d⟩ hq
      have hd_dvd : d ∣ r := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hq).2).1
      exact Sigma.ext (Nat.mul_div_cancel' hd_dvd) (heq_of_eq rfl)
    · rintro ⟨d, k⟩ hp
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      dsimp; rw [Nat.mul_div_right k hd1]
  -- Simplify `(μ(r) / J_{2σ}(r)) * J_σ(r)` for each `r ∈ Icc 1 D`.
  have hterm_id1 : ∀ r ∈ Finset.Icc 1 D,
      ((ArithmeticFunction.moebius r : ℝ) / jordanRpow (2 * σ) r) * jordanRpow σ r =
        (ArithmeticFunction.moebius r : ℝ) / ∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ + 1) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases hsq : Squarefree r
    · rw [jordanRpow_eq_prod_of_squarefree (2 * σ) (by omega) hsq,
        jordanRpow_eq_prod_of_squarefree σ (by omega) hsq]
      have hfac :
          (∏ p ∈ r.primeFactors, ((p : ℝ) ^ (2 * σ) - 1)) =
            (∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ - 1)) *
              (∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ + 1)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have h2 : (p : ℝ) ^ (2 * σ) = ((p : ℝ) ^ σ) ^ 2 := by
          rw [mul_comm 2 σ, Real.rpow_mul hp_nn, Real.rpow_two]
        rw [h2]; ring
      have hne1 : (∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ - 1)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_gt1 : (1 : ℝ) < (p : ℝ) ^ σ :=
          Real.one_lt_rpow (by exact_mod_cast hpp.one_lt) hσ
        linarith
      have hne2 : (∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ + 1)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
        have : 0 ≤ (p : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg p) _
        linarith
      rw [hfac]
      field_simp [hne1, hne2]
    · have hmu0 : ArithmeticFunction.moebius r = 0 := by
        by_contra hne
        exact hsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
      simp [hmu0]
  have hterm_id2 : ∀ r ∈ Finset.Icc 1 D,
      (ArithmeticFunction.moebius r : ℝ) / (∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ + 1)) =
        (r : ℝ) ^ (-σ) *
          _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [_root_.RHTower.DampedMobius.dampedMobius, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.intCoe_apply, ArithmeticFunction.prodPrimeFactors_apply (by omega)]
    by_cases hsq : Squarefree r
    · rw [rpow_eq_prod_primeFactors_of_squarefree (-σ) (by omega) hsq]
      have hprod_eq :
          (∏ p ∈ r.primeFactors, (p : ℝ) ^ (-σ)) *
              (∏ p ∈ r.primeFactors, selbergPrimeDamping σ p) =
            (∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ + 1))⁻¹ := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
        have hps_ne : (p : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hp_pos σ).ne'
        unfold selbergPrimeDamping
        rw [Real.rpow_neg hp_pos.le]
        have h1_ne : 1 + ((p : ℝ) ^ σ)⁻¹ ≠ 0 := by positivity
        have h2_ne : (p : ℝ) ^ σ + 1 ≠ 0 := by positivity
        field_simp [hps_ne, h1_ne, h2_ne]
      calc (ArithmeticFunction.moebius r : ℝ) / (∏ p ∈ r.primeFactors, ((p : ℝ) ^ σ + 1))
          = (ArithmeticFunction.moebius r : ℝ) *
              ((∏ p ∈ r.primeFactors, (p : ℝ) ^ (-σ)) *
                (∏ p ∈ r.primeFactors, selbergPrimeDamping σ p)) := by
            rw [hprod_eq, div_eq_mul_inv]
        _ = (∏ p ∈ r.primeFactors, (p : ℝ) ^ (-σ)) *
              ((ArithmeticFunction.moebius r : ℝ) *
                ∏ p ∈ r.primeFactors, selbergPrimeDamping σ p) := by ring
    · have hmu0 : ArithmeticFunction.moebius r = 0 := by
        by_contra hne
        exact hsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
      simp [hmu0]
  rw [hstep1]
  refine ⟨by rw [Finset.sum_congr rfl hterm_id1], ?_⟩
  rw [Finset.sum_congr rfl hterm_id1, Finset.sum_congr rfl hterm_id2]

private lemma selbergPrimeDamping_bounds {σ : ℝ} (hσ : 1 / 2 < σ) :
    (∀ p : ℕ, p.Prime → |selbergPrimeDamping σ p| ≤ 1) ∧
    Summable ({p : ℕ | p.Prime}.indicator fun p : ℕ => (1 - selbergPrimeDamping σ p) / (p : ℝ)) := by
  have h1 : ∀ p : ℕ, p.Prime → |selbergPrimeDamping σ p| ≤ 1 := by
    intro p _
    unfold selbergPrimeDamping
    have hnn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  refine ⟨h1, ?_⟩
  have hmaj : Summable (fun p : ℕ => ((p : ℝ) ^ (1 + σ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine Summable.of_nonneg_of_le
    (fun p => Set.indicator_nonneg (fun p hp =>
      div_nonneg (by linarith [le_abs_self (selbergPrimeDamping σ p), h1 p hp]) (Nat.cast_nonneg p)) p)
    (fun p => ?_) hmaj
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ {q : ℕ | q.Prime} from hp)]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    unfold selbergPrimeDamping
    have hnn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp_pos.le _
    have hsub : 1 - (1 + (p : ℝ) ^ (-σ))⁻¹ ≤ (p : ℝ) ^ (-σ) := by
      have hden : 0 < 1 + (p : ℝ) ^ (-σ) := by linarith
      have hid : 1 - (1 + (p : ℝ) ^ (-σ))⁻¹ = (p : ℝ) ^ (-σ) / (1 + (p : ℝ) ^ (-σ)) := by
        field_simp [hden.ne']; ring
      rw [hid]
      exact div_le_self hnn (by linarith)
    calc (1 - (1 + (p : ℝ) ^ (-σ))⁻¹) / (p : ℝ)
        ≤ (p : ℝ) ^ (-σ) / (p : ℝ) := div_le_div_of_nonneg_right hsub hp_pos.le
      _ = ((p : ℝ) ^ (1 + σ))⁻¹ := by
          rw [div_eq_mul_inv, Real.rpow_neg hp_pos.le, ← mul_inv]
          congr 1
          calc (p : ℝ) ^ σ * (p : ℝ) = (p : ℝ) ^ σ * (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (p : ℝ) ^ (1 + σ) := by rw [← Real.rpow_add hp_pos, add_comm]
  · rw [Set.indicator_of_notMem (show p ∉ {q : ℕ | q.Prime} from hp)]
    positivity

/-- **Unboundedness of `selbergJordanLinearEval D σ` across `1 / 2 < σ < zeroReSup`:**
even though `selbergDirichletL2Tail σ (selbergJordanWeight D σ) → 0` unconditionally, the real-axis
linear evaluation `D ↦ |selbergJordanLinearEval D σ|` is unbounded above at every
`σ ∈ (1 / 2, zeroReSup)`. -/
theorem not_bddAbove_selbergJordanLinearEval_of_lt_zeroReSup
    {σ : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < _root_.RHTower.zeroReSup) :
    ¬ BddAbove (Set.range (fun D : ℕ => |selbergJordanLinearEval D σ|)) := by
  rintro ⟨B, hB⟩
  have hσ_lt1 : σ < 1 := lt_of_lt_of_le hσ_hi _root_.RHTower.zeroReSup_le_one
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hsum_zeta, h1_le_zeta⟩ := summable_realZetaSeries (by linarith : 1 < 2 * σ)
  set M_cap : ℝ := (max B 0 + 1) * realZetaSeries (2 * σ)
  have hM_pos : 0 < M_cap := by dsimp only [M_cap]; positivity
  let a_seq (r : ℕ) : ℝ := _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) r
  let S_part (D : ℕ) : ℝ := ∑ r ∈ Finset.Icc 1 D, (r : ℝ) ^ (-σ) * a_seq r
  have hS_bd : ∀ D : ℕ, |S_part D| ≤ M_cap := by
    intro D
    rcases eq_or_ne D 0 with rfl | hD0
    · dsimp only [S_part]; simp [hM_pos.le]
    · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
      have hG_ge1 : 1 ≤ selbergJordanMass D σ := one_le_selbergJordanMass hD1 hσ0
      have hG_le : selbergJordanMass D σ ≤ realZetaSeries (2 * σ) :=
        (selbergJordanMass_radical_squeeze hD1 hσ_lo).2
      have hid := (sum_selbergJordanWeight_rpow_neg_eq hD1 hσ0).2
      have hlin_le : |selbergJordanLinearEval D σ| ≤ max B 0 + 1 := by
        have := hB (Set.mem_range_self D)
        linarith [le_max_left B 0]
      have hS_eq : S_part D = selbergJordanMass D σ * selbergJordanLinearEval D σ := by
        dsimp only [S_part, a_seq]
        rw [hid, ← mul_assoc, mul_one_div_cancel (by linarith), one_mul]
      rw [hS_eq, abs_mul, abs_of_pos (by linarith)]
      dsimp only [M_cap]
      calc selbergJordanMass D σ * |selbergJordanLinearEval D σ|
          ≤ realZetaSeries (2 * σ) * (max B 0 + 1) :=
            mul_le_mul hG_le hlin_le (abs_nonneg _) (by linarith)
        _ = (max B 0 + 1) * realZetaSeries (2 * σ) := mul_comm _ _
  -- Monotone real discrete Abel summation: `|∑_{1 ≤ r ≤ N} a_seq r| ≤ 2 M_cap N^σ`.
  have habel_real : ∀ N : ℕ, 1 ≤ N →
      (∑ r ∈ Finset.Icc 1 N, a_seq r) =
        (N : ℝ) ^ σ * S_part N -
          ∑ r ∈ Finset.Ico 1 N, (((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ) * S_part r := by
    intro N hN1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN1
    induction d with
    | zero =>
      dsimp only [S_part]
      have h1 : Finset.Icc 1 1 = {1} := by ext r; simp
      rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, sub_zero, h1,
        Finset.sum_singleton, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
        Real.one_rpow, one_mul, one_mul]
    | succ d ih =>
      have h1d : 1 ≤ 1 + d := by omega
      have hsplit_icc : Finset.Icc 1 (1 + (d + 1)) = insert (1 + d + 1) (Finset.Icc 1 (1 + d)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep_S : S_part (1 + (d + 1)) =
          S_part (1 + d) + ((1 + d + 1 : ℕ) : ℝ) ^ (-σ) * a_seq (1 + d + 1) := by
        dsimp only [S_part]
        rw [hsplit_icc, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]
      have hpow_cancel :
          ((1 + d + 1 : ℕ) : ℝ) ^ σ * ((1 + d + 1 : ℕ) : ℝ) ^ (-σ) = 1 := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)), add_neg_cancel, Real.rpow_zero]
      rw [hsplit_icc, Finset.sum_insert (by simp [Finset.mem_Icc]), ih h1d,
        show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Ico_succ_top h1d,
        show (1 + d) + 1 = 1 + (d + 1) by omega, hstep_S]
      calc a_seq (1 + d + 1) +
            (((1 + d : ℕ) : ℝ) ^ σ * S_part (1 + d) -
              ∑ x ∈ Finset.Ico 1 (1 + d), (((x + 1 : ℕ) : ℝ) ^ σ - (x : ℝ) ^ σ) * S_part x)
          = a_seq (1 + d + 1) * (((1 + d + 1 : ℕ) : ℝ) ^ σ * ((1 + d + 1 : ℕ) : ℝ) ^ (-σ)) +
              (((1 + d : ℕ) : ℝ) ^ σ * S_part (1 + d) -
                ∑ x ∈ Finset.Ico 1 (1 + d), (((x + 1 : ℕ) : ℝ) ^ σ - (x : ℝ) ^ σ) * S_part x) := by
            rw [hpow_cancel, mul_one]
        _ = ((1 + (d + 1) : ℕ) : ℝ) ^ σ *
              (S_part (1 + d) + ((1 + d + 1 : ℕ) : ℝ) ^ (-σ) * a_seq (1 + d + 1)) -
            ((∑ x ∈ Finset.Ico 1 (1 + d), (((x + 1 : ℕ) : ℝ) ^ σ - (x : ℝ) ^ σ) * S_part x) +
              (((1 + d + 1 : ℕ) : ℝ) ^ σ - ((1 + d : ℕ) : ℝ) ^ σ) * S_part (1 + d)) := by
            rw [show (1 + (d + 1) : ℕ) = 1 + d + 1 by omega]; ring
  have htelesc : ∀ N : ℕ, 1 ≤ N →
      (∑ r ∈ Finset.Ico 1 N, (((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ)) = (N : ℝ) ^ σ - 1 := by
    intro N hN1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN1
    induction d with
    | zero => simp
    | succ d ih =>
      have h1d : 1 ≤ 1 + d := by omega
      rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Ico_succ_top h1d, ih h1d]
      ring
  have hbigO :
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) n) =O[atTop]
        fun x : ℝ => x ^ σ := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * M_cap, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    set N : ℕ := ⌊x⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx1)
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le σ)]
    change |∑ r ∈ Finset.Icc 1 N, a_seq r| ≤ 2 * M_cap * x ^ σ
    rw [habel_real N hN1]
    have hsub := abs_sub ((N : ℝ) ^ σ * S_part N)
      (∑ r ∈ Finset.Ico 1 N, (((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ) * S_part r)
    have ht1 : |(N : ℝ) ^ σ * S_part N| ≤ M_cap * (N : ℝ) ^ σ := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) σ), mul_comm]
      exact mul_le_mul_of_nonneg_right (hS_bd N) (Real.rpow_nonneg (Nat.cast_nonneg N) σ)
    have ht2 : |∑ r ∈ Finset.Ico 1 N, (((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ) * S_part r| ≤
        M_cap * (N : ℝ) ^ σ := by
      calc |∑ r ∈ Finset.Ico 1 N, (((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ) * S_part r|
          ≤ ∑ r ∈ Finset.Ico 1 N, |(((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ) * S_part r| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 N, ((((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ) * M_cap) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hdiff_nn : 0 ≤ ((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ :=
              sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg r)
                (by exact_mod_cast (Nat.le_succ r)) hσ0.le)
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hS_bd r) hdiff_nn
        _ = (∑ r ∈ Finset.Ico 1 N, (((r + 1 : ℕ) : ℝ) ^ σ - (r : ℝ) ^ σ)) * M_cap :=
            (Finset.sum_mul _ _ _).symm
        _ = ((N : ℝ) ^ σ - 1) * M_cap := by rw [htelesc N hN1]
        _ ≤ M_cap * (N : ℝ) ^ σ := by nlinarith [hM_pos]
    have hN_pow_le : (N : ℝ) ^ σ ≤ x ^ σ := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_x hσ0.le
    nlinarith [hsub, ht1, ht2, hM_pos, hN_pow_le]
  obtain ⟨hf_le1, hsum_p⟩ := selbergPrimeDamping_bounds hσ_lo
  have hzf : ∀ z : ℂ, σ < z.re → riemannZeta z ≠ 0 := fun _ hz =>
    _root_.RHTower.DampedMobius.riemannZeta_ne_zero_of_isBigO_of_summable
      hf_le1 hsum_p hσ0.le hσ_lt1 hbigO hz
  have hsup_le : _root_.RHTower.zeroReSup ≤ σ := by
    refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun q => ?_
    by_contra hgt
    exact hzf (q.1 : ℂ) (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q)
  linarith

private lemma summable_divisorSum_selbergPrimeDamping {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun m : ℕ =>
      _root_.RHTower.DampedMobius.divisorSum (selbergPrimeDamping σ) m * (m : ℝ) ^ (-σ)) := by
  obtain ⟨hf_le1, _⟩ := selbergPrimeDamping_bounds hσ
  obtain ⟨hsum_zeta, _⟩ := summable_realZetaSeries (by linarith : 1 < 2 * σ)
  let g_div := _root_.RHTower.DampedMobius.divisorSum (selbergPrimeDamping σ)
  let F (m : ℕ) : ℝ := g_div m * (m : ℝ) ^ (-σ)
  have hF_nn : ∀ m : ℕ, 0 ≤ F m := fun m =>
    mul_nonneg (_root_.RHTower.DampedMobius.divisorSum_nonneg hf_le1 m)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  -- Local prime-power geometric constant `C_loc := max 2 (max ((1 - 2^{-σ})⁻¹) ((1 - 3^{-σ})⁻¹))`.
  set C_loc : ℝ := max 2 (max ((1 - (2 : ℝ) ^ (-σ))⁻¹) ((1 - (3 : ℝ) ^ (-σ))⁻¹))
  have hC_loc_ge2 : (2 : ℝ) ≤ C_loc := le_max_left _ _
  have hinv_le_Cloc : ∀ p : ℕ, p.Prime → (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ C_loc := by
    intro p hp
    have hp2 : 2 ≤ p := hp.two_le
    by_cases hp4 : p < 4
    · have hcases : p = 2 ∨ p = 3 := by omega
      rcases hcases with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · have hp_ge4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hp4)
      have h4_half : (2 : ℝ) ≤ (4 : ℝ) ^ σ := by
        have h2_sq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul zero_le_two]; norm_num
          _ = (4 : ℝ) ^ (1 / 2 : ℝ) := by rw [← h2_sq]
          _ ≤ (4 : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.le
      have hps_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ σ :=
        h4_half.trans (Real.rpow_le_rpow (by norm_num) hp_ge4 (by linarith))
      have hneg_le : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith)]
        have : (1 : ℝ) / 2 = (2 : ℝ)⁻¹ := by norm_num
        rw [this]
        exact inv_anti₀ two_pos hps_ge2
      rw [← one_div]
      exact (_root_.RHTower.DampedMobius.inv_one_sub_le_two hneg_le).trans hC_loc_ge2
  set B_exp : ℝ := Real.exp (C_loc * realZetaSeries (2 * σ))
  refine summable_of_sum_range_le (c := B_exp) hF_nn fun N => ?_
  have hF0 : F 0 = 0 := by
    dsimp only [F, g_div]
    rw [(_root_.RHTower.DampedMobius.divisorSum (selbergPrimeDamping σ)).map_zero, zero_mul]
  have hF1 : F 1 = 1 := by
    dsimp only [F, g_div]
    rw [(_root_.RHTower.DampedMobius.isMultiplicative_divisorSum _).map_one, Nat.cast_one,
      Real.one_rpow, one_mul]
  have hmul : ∀ {a b : ℕ}, a.Coprime b → F (a * b) = F a * F b := by
    intro a b hcop
    dsimp only [F, g_div]
    rw [(_root_.RHTower.DampedMobius.isMultiplicative_divisorSum _).map_mul_of_coprime hcop,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  have hloc : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖F (p ^ k)‖) := by
    intro p hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hq_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hq_lt1 : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg p)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 (by linarith))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left 2)
    rw [Real.norm_of_nonneg (hF_nn _)]
    dsimp only [F, g_div]
    have hg_le2 : _root_.RHTower.DampedMobius.divisorSum (selbergPrimeDamping σ) (p ^ k) ≤ 2 := by
      rw [_root_.RHTower.DampedMobius.divisorSum_apply_prime_pow _ hp]
      split_ifs
      · norm_num
      · linarith [neg_abs_le (selbergPrimeDamping σ p), hf_le1 p hp]
    have hpow_eq : ((p ^ k : ℕ) : ℝ) ^ (-σ) = ((p : ℝ) ^ (-σ)) ^ k := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm (k : ℝ), Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right hg_le2 (pow_nonneg hq_nn k)
  have hhas := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := F) hF1 hmul hloc (Finset.range N)).2
  have hsub : ∀ n ∈ (Finset.range N).filter (· ≠ 0), n ∈ Nat.factoredNumbers (Finset.range N) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine Nat.mem_factoredNumbers.mpr ⟨hn.2, fun p hp => ?_⟩
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_of_mem_primeFactorsList hp) hn.1)
  have hrange : (∑ i ∈ Finset.range N, F i) = ∑ i ∈ (Finset.range N).filter (· ≠ 0), F i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; subst h; exact hF0
  have hle1 : (∑ i ∈ (Finset.range N).filter (· ≠ 0), F i) ≤
      ∏ p ∈ (Finset.range N).filter Nat.Prime, ∑' k : ℕ, F (p ^ k) := by
    rw [← Finset.sum_subtype_of_mem F hsub]
    exact sum_le_hasSum _ (fun i _ => hF_nn _) hhas
  have hfactor : ∀ p ∈ (Finset.range N).filter Nat.Prime,
      (∑' k : ℕ, F (p ^ k)) ≤ Real.exp (C_loc * (if p = 0 then 0 else (p : ℝ) ^ (-(2 * σ)))) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hq_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp_pos.le _
    have hq_lt1 : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg hp_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 (by linarith))
    have hterm_k : ∀ k : ℕ,
        F (p ^ (k + 1)) =
          (1 - selbergPrimeDamping σ p) * (p : ℝ) ^ (-σ) * ((p : ℝ) ^ (-σ)) ^ k := by
      intro k
      dsimp only [F, g_div]
      rw [_root_.RHTower.DampedMobius.divisorSum_apply_prime_pow _ hpp,
        if_neg (Nat.succ_ne_zero k), Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (k + 1),
        ← Real.rpow_mul hp_pos.le, mul_comm ((k + 1 : ℕ) : ℝ), Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, Real.rpow_add hp_pos,
        Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      ring
    have hsum_k : Summable (fun k : ℕ => F (p ^ k)) := by
      rw [← summable_nat_add_iff 1]
      simp_rw [hterm_k]
      exact (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
    rw [hsum_k.tsum_eq_zero_add, pow_zero, hF1]
    simp_rw [hterm_k]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1, if_neg hpp.ne_zero]
    have h1f_le : 1 - selbergPrimeDamping σ p ≤ (p : ℝ) ^ (-σ) := by
      unfold selbergPrimeDamping
      have hden : 0 < 1 + (p : ℝ) ^ (-σ) := by linarith
      have hid : 1 - (1 + (p : ℝ) ^ (-σ))⁻¹ = (p : ℝ) ^ (-σ) / (1 + (p : ℝ) ^ (-σ)) := by
        field_simp [hden.ne']; ring
      rw [hid]; exact div_le_self hq_nn (by linarith)
    have hprod_2σ : (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-(2 * σ)) := by
      rw [← Real.rpow_add hp_pos]; congr 1; ring
    have htail_le :
        (1 - selbergPrimeDamping σ p) * (p : ℝ) ^ (-σ) * (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
          C_loc * (p : ℝ) ^ (-(2 * σ)) := by
      have hc0 : 0 ≤ 1 - selbergPrimeDamping σ p := by
        linarith [le_abs_self (selbergPrimeDamping σ p), hf_le1 p hpp]
      calc (1 - selbergPrimeDamping σ p) * (p : ℝ) ^ (-σ) * (1 - (p : ℝ) ^ (-σ))⁻¹
          ≤ ((p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ)) * C_loc :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1f_le hq_nn) (hinv_le_Cloc p hpp)
              (inv_nonneg.mpr (by linarith)) (by positivity)
        _ = C_loc * (p : ℝ) ^ (-(2 * σ)) := by rw [hprod_2σ, mul_comm]
    calc 1 + (1 - selbergPrimeDamping σ p) * (p : ℝ) ^ (-σ) * (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ 1 + C_loc * (p : ℝ) ^ (-(2 * σ)) := by linarith
      _ ≤ Real.exp (C_loc * (p : ℝ) ^ (-(2 * σ))) :=
          by linarith [Real.add_one_le_exp (C_loc * (p : ℝ) ^ (-(2 * σ)))]
  have hprod :
      (∏ p ∈ (Finset.range N).filter Nat.Prime, ∑' k : ℕ, F (p ^ k)) ≤
        Real.exp (C_loc * ∑ p ∈ (Finset.range N).filter Nat.Prime,
          (if p = 0 then (0 : ℝ) else (p : ℝ) ^ (-(2 * σ)))) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod (fun p _ => tsum_nonneg fun k => hF_nn _) hfactor
  have hsum_le_zeta :
      (∑ p ∈ (Finset.range N).filter Nat.Prime,
        (if p = 0 then (0 : ℝ) else (p : ℝ) ^ (-(2 * σ)))) ≤ realZetaSeries (2 * σ) :=
    hsum_zeta.sum_le_tsum _ fun n _ => by split_ifs <;> positivity
  rw [hrange]
  calc (∑ i ∈ (Finset.range N).filter (· ≠ 0), F i)
      ≤ ∏ p ∈ (Finset.range N).filter Nat.Prime, ∑' k : ℕ, F (p ^ k) := hle1
    _ ≤ Real.exp (C_loc * ∑ p ∈ (Finset.range N).filter Nat.Prime,
          (if p = 0 then (0 : ℝ) else (p : ℝ) ^ (-(2 * σ)))) := hprod
    _ ≤ B_exp := by
        dsimp only [B_exp]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le_zeta (by linarith))

/-- **Boundedness of `selbergJordanLinearEval D σ` across `zeroReSup < σ`:**
for every `σ > zeroReSup`, `D ↦ |selbergJordanLinearEval D σ|` is bounded above. -/
theorem bddAbove_selbergJordanLinearEval_of_zeroReSup_lt
    {σ : ℝ} (hσ : _root_.RHTower.zeroReSup < σ) :
    BddAbove (Set.range (fun D : ℕ => |selbergJordanLinearEval D σ|)) := by
  have hσ_half : 1 / 2 < σ := lt_of_le_of_lt _root_.RHTower.half_le_zeroReSup hσ
  have hσ0 : 0 < σ := by linarith
  obtain ⟨_, ⟨C_mu, hC_mu⟩⟩ :=
    bddAbove_norm_dirichletSurgPoly_moebius_of_zeroReSup_lt_re
      (s := (σ : ℂ)) (by simpa only [Complex.ofReal_re] using hσ)
  set B_mu : ℝ := max C_mu 0 + 1
  have hmu_bd : ∀ K : ℕ,
      |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ (-σ)| ≤ B_mu := by
    intro K
    have hnorm_eq :
        ‖dirichletSurgPoly K moebiusReal (σ : ℂ)‖ =
          |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ (-σ)| := by
      have hcast :
          dirichletSurgPoly K moebiusReal (σ : ℂ) =
            (((∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
        unfold dirichletSurgPoly moebiusReal
        push_cast
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        rw [Complex.ofReal_cpow hd_pos.le, Complex.ofReal_neg, Complex.ofReal_natCast]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm_eq]
    have := hC_mu (Set.mem_range_self K)
    dsimp only [B_mu]; linarith [le_max_left C_mu 0]
  have hsum_div := summable_divisorSum_selbergPrimeDamping hσ_half
  obtain ⟨hf_le1, _⟩ := selbergPrimeDamping_bounds hσ_half
  let g_div := _root_.RHTower.DampedMobius.divisorSum (selbergPrimeDamping σ)
  -- Convolution identity `dampedMobius (selbergPrimeDamping σ) = g_div * moebius`.
  have hconv_dm :
      _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) =
        g_div * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
    dsimp only [g_div]
    rw [← _root_.RHTower.DampedMobius.dampedMobius_mul_zeta (selbergPrimeDamping σ),
      mul_assoc, coe_real_zeta_mul_moebius, mul_one]
  set M_tot : ℝ := B_mu * (∑' m : ℕ, g_div m * (m : ℝ) ^ (-σ))
  refine ⟨M_tot, ?_⟩
  rintro _ ⟨D, rfl⟩
  dsimp only
  rcases eq_or_ne D 0 with rfl | hD0
  · unfold selbergJordanLinearEval
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, abs_zero]
    dsimp only [M_tot, B_mu]
    exact mul_nonneg (by positivity)
      (tsum_nonneg fun m =>
        mul_nonneg (_root_.RHTower.DampedMobius.divisorSum_nonneg hf_le1 m)
          (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hG_ge1 : 1 ≤ selbergJordanMass D σ := one_le_selbergJordanMass hD1 hσ0
    rw [(sum_selbergJordanWeight_rpow_neg_eq hD1 hσ0).2, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / selbergJordanMass D σ)]
    have h1G_le1 : 1 / selbergJordanMass D σ ≤ 1 := div_le_one_of_le₀ hG_ge1 (by linarith)
    -- Rearrange `∑_{1 ≤ r ≤ D} r^{-σ} ((g_div * μ) r)` by `m ∈ [1, D]` and `d ∈ [1, D / m]`.
    have hrearr :
        (∑ r ∈ Finset.Icc 1 D,
            (r : ℝ) ^ (-σ) *
              _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) r) =
          ∑ m ∈ Finset.Icc 1 D,
            (g_div m * (m : ℝ) ^ (-σ)) *
              ∑ d ∈ Finset.Icc 1 (D / m), (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ (-σ) := by
      have hlhs :
          (∑ r ∈ Finset.Icc 1 D,
              (r : ℝ) ^ (-σ) *
                _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) r) =
            ∑ q ∈ (Finset.Icc 1 D).sigma (fun r => r.divisors),
              (q.1 : ℝ) ^ (-σ) * (g_div q.2 * (ArithmeticFunction.moebius (q.1 / q.2) : ℝ)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hv := congrFun (congrArg DFunLike.coe hconv_dm) r
        rw [hv, ArithmeticFunction.mul_apply]
        simp_rw [ArithmeticFunction.intCoe_apply]
        rw [Nat.sum_divisorsAntidiagonal (fun m d => g_div m * (ArithmeticFunction.moebius d : ℝ)),
          Finset.mul_sum]
      have hrhs :
          (∑ m ∈ Finset.Icc 1 D,
              (g_div m * (m : ℝ) ^ (-σ)) *
                ∑ d ∈ Finset.Icc 1 (D / m), (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ (-σ)) =
            ∑ p ∈ (Finset.Icc 1 D).sigma (fun m => Finset.Icc 1 (D / m)),
              ((p.1 * p.2 : ℕ) : ℝ) ^ (-σ) * (g_div p.1 * (ArithmeticFunction.moebius p.2 : ℝ)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg d)]
        ring
      rw [hlhs, hrhs]
      refine Finset.sum_nbij' (fun q => ⟨q.2, q.1 / q.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨r, m⟩ hq
        obtain ⟨hr, hm_div⟩ := Finset.mem_sigma.mp hq
        obtain ⟨hr1, hrD⟩ := Finset.mem_Icc.mp hr
        have hm_dvd : m ∣ r := (Nat.mem_divisors.mp hm_div).1
        have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hm_dvd hr1
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, (Nat.le_of_dvd hr1 hm_dvd).trans hrD⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 hm_dvd) hm1, Nat.div_le_div_right hrD⟩⟩
      · rintro ⟨m, d⟩ hp
        obtain ⟨hm, hd⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
        obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
        have hmd_D : m * d ≤ D := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp hd_hi
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hd1, hmd_D⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right m d, Nat.ne_zero_of_lt (Nat.mul_pos hm1 hd1)⟩⟩
      · rintro ⟨r, m⟩ hq
        have hm_dvd : m ∣ r := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hq).2).1
        exact Sigma.ext (Nat.mul_div_cancel' hm_dvd) (heq_of_eq rfl)
      · rintro ⟨m, d⟩ hp
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
        exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right d hm1))
      · rintro ⟨r, m⟩ hq
        have hm_dvd : m ∣ r := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hq).2).1
        dsimp; rw [Nat.mul_div_cancel' hm_dvd]
    have hsum_bd :
        |∑ r ∈ Finset.Icc 1 D,
            (r : ℝ) ^ (-σ) *
              _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) r| ≤ M_tot := by
      rw [hrearr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ m ∈ Finset.Icc 1 D,
              |(g_div m * (m : ℝ) ^ (-σ)) *
                ∑ d ∈ Finset.Icc 1 (D / m), (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ (-σ)|)
          ≤ ∑ m ∈ Finset.Icc 1 D, ((g_div m * (m : ℝ) ^ (-σ)) * B_mu) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hgm_nn : 0 ≤ g_div m * (m : ℝ) ^ (-σ) :=
              mul_nonneg (_root_.RHTower.DampedMobius.divisorSum_nonneg hf_le1 m)
                (Real.rpow_nonneg (Nat.cast_nonneg m) _)
            rw [abs_mul, abs_of_nonneg hgm_nn]
            exact mul_le_mul_of_nonneg_left (hmu_bd (D / m)) hgm_nn
        _ = B_mu * ∑ m ∈ Finset.Icc 1 D, (g_div m * (m : ℝ) ^ (-σ)) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ M_tot := by
            dsimp only [M_tot]
            refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [B_mu]; positivity)
            exact hsum_div.sum_le_tsum (Finset.Icc 1 D) fun m _ =>
              mul_nonneg (_root_.RHTower.DampedMobius.divisorSum_nonneg hf_le1 m)
                (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    calc (1 / selbergJordanMass D σ) *
          |∑ r ∈ Finset.Icc 1 D,
              (r : ℝ) ^ (-σ) *
                _root_.RHTower.DampedMobius.dampedMobius (selbergPrimeDamping σ) r|
        ≤ 1 * M_tot := mul_le_mul h1G_le1 hsum_bd (abs_nonneg _) zero_le_one
      _ = M_tot := one_mul _

/-- **`SelbergJordanLinearBoundedReading` is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`:**
even though the `L²` tail energy `selbergDirichletL2Tail σ (selbergJordanWeight D σ)` tends to `0`
at **every** `σ > 1 / 2`, boundedness of the real-axis linear evaluation `selbergJordanLinearEval D σ`
across `σ ∈ (1 / 2 + β, 1)` measures the exact global zero width `zetaZeroWidth`. -/
theorem isRuler_selbergJordanLinearBounded :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) SelbergJordanLinearBoundedReading := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  constructor
  · intro hsup σ hσ_lo _hσ_hi
    exact bddAbove_selbergJordanLinearEval_of_zeroReSup_lt (lt_of_le_of_lt hsup hσ_lo)
  · intro hread
    by_contra h_gt
    replace h_gt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp h_gt
    have hsup_le1 := _root_.RHTower.zeroReSup_le_one
    set σ₀ : ℝ := ((1 / 2 + β) + _root_.RHTower.zeroReSup) / 2
    have hσ0_lo : 1 / 2 + β < σ₀ := by dsimp only [σ₀]; linarith
    have hσ0_lt_sup : σ₀ < _root_.RHTower.zeroReSup := by dsimp only [σ₀]; linarith
    have hσ0_lt1 : σ₀ < 1 := lt_of_lt_of_le hσ0_lt_sup hsup_le1
    exact not_bddAbove_selbergJordanLinearEval_of_lt_zeroReSup
      (by linarith : 1 / 2 < σ₀) hσ0_lt_sup (hread σ₀ hσ0_lo hσ0_lt1)

private lemma zeroReSup_le_69993_div_80000 : _root_.RHTower.zeroReSup ≤ 69993 / 80000 := by
  refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun z => ?_
  by_contra hgt
  exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
    (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy z)

/-- **Unconditional Stage-3 seed (`β = 29993 / 80000`) for `SelbergJordanLinearBoundedReading`.** -/
theorem selbergJordanLinearBounded_sub_69993_seed :
    SelbergJordanLinearBoundedReading (29993 / 80000) := by
  have hw_le : zetaZeroWidth ≤ 29993 / 80000 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have := zeroReSup_le_69993_div_80000
    linarith
  exact (isRuler_selbergJordanLinearBounded (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp hw_le

/-- **Real-axis `RiemannHypothesis` equivalence for the `L²`-optimal Selberg–Jordan mollifier on
`1 / 2 < σ ≤ 69993 / 80000`:**
`RiemannHypothesis` holds if and only if for every real `σ ∈ (1 / 2, 69993 / 80000]`,
`D ↦ |selbergJordanLinearEval D σ|` is bounded above. -/
theorem rh_iff_selbergJordanLinearBounded_sub_69993 :
    RiemannHypothesis ↔
      ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 69993 / 80000 →
        BddAbove (Set.range (fun D : ℕ => |selbergJordanLinearEval D σ|)) := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
  constructor
  · intro h0 σ hσ_lo _
    have hread : SelbergJordanLinearBoundedReading 0 :=
      (isRuler_selbergJordanLinearBounded 0 ⟨le_rfl, by norm_num⟩).mp (by linarith [h0])
    exact hread σ (by linarith) (by linarith)
  · intro hsub
    have hread : SelbergJordanLinearBoundedReading 0 := by
      intro σ hσ_lo hσ_hi
      by_cases hle : σ ≤ 69993 / 80000
      · exact hsub σ (by linarith) hle
      · exact bddAbove_selbergJordanLinearEval_of_zeroReSup_lt
          (lt_of_le_of_lt zeroReSup_le_69993_div_80000 (not_le.mp hle))
    have hw_le := (isRuler_selbergJordanLinearBounded 0 ⟨le_rfl, by norm_num⟩).mpr hread
    exact le_antisymm hw_le GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg

#print axioms selbergJordanWeight_at_one
#print axioms selbergDirichletL2_pythagorean_identity
#print axioms selbergJordanMass_radical_squeeze
#print axioms selbergDirichletL2Tail_le_rpow_and_tendsto_zero
#print axioms sum_selbergJordanWeight_rpow_neg_eq
#print axioms not_bddAbove_selbergJordanLinearEval_of_lt_zeroReSup
#print axioms bddAbove_selbergJordanLinearEval_of_zeroReSup_lt
#print axioms isRuler_selbergJordanLinearBounded
#print axioms selbergJordanLinearBounded_sub_69993_seed
#print axioms rh_iff_selbergJordanLinearBounded_sub_69993

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end