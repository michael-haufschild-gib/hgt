import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AntipodalAmplificationAndMultiPointWitnessExclusion
import GaloisForLFunctions.RHTower.EMCarrier

/-!
# Uncentered Reduced-Progression Power Cancellation, Principal Periodic-Euler Pole Drift, and Zero-Locus Decomposition of the Principal Vaughan–Euler Defect

This module resolves the principal-channel (`χ = 1`) and `residueProgressionMean` structure in
Route LSS (`AntipodalAmplificationAndMultiPointWitnessExclusion.lean`,
`VaughanStrideDispersionAndTwistedPrimeGas.lean`):

1. **Uncentered reduced-progression `ℓ²`, `ℓ^∞`, and mean power cancellation
   (`sum_normSq_all_vaughanEulerDefect_and_uncentered_progression_le_rpow`,
   `norm_residueProgressionDefect_and_mean_le_rpow`)**:
   across every `0 < Re s < 1 / 2` and every `Im s ∈ ℝ`, at `q = n + 1 ≥ 2`,
   `D = ⌊q^{(1 - 2 Re s) / 2}⌋₊`, `M = vaughanDispersionOrder q s`, and `N = 2 q M + q - 1`,
   retaining `χ = 1` in the character second moment bounds the **uncentered** progression energy
   `∑_{u ∈ (ZMod q)ˣ} ‖residueProgressionDefect n D N M (1 - conj s) u‖²` by
   `residueProgressionVarianceConstant s * q^{-(1 - 2 Re s)^2 / 4}`, giving uniform `ℓ^∞` decay
   `O_s(q^{-(1 - 2 Re s)^2 / 8})` on every individual reduced progression `u` and `φ(q)^{-1/2}`-enhanced
   decay `O_s(φ(q)^{-1/2} q^{-(1 - 2 Re s)^2 / 8})` on `residueProgressionMean`.

2. **Exact prime-modulus principal periodic-Euler pole-drift law
   (`charPartialSum_principal_prime_eq`, `principalEMConstant`,
   `norm_charPartialSum_principal_prime_sub_zeta_add_pole_le`,
   `norm_periodicEulerPartialSum_principal_prime_sub_zeta_add_pole_le`)**:
   for every prime `p`, `charPartialSum (1 : DirichletCharacter ℂ p) z K = dirichletPoly K z - p^{-z} dirichletPoly (K / p) z`.
   First-order Euler–Maclaurin continuation (`RHTower.zeta_sub_emCarrier_norm_le`) proves that
   `periodicEulerPartialSum 1_p N M z` equals `(1 - p^{-z}) ζ(z) + ((p - 1) / p) (strideMean p 1)^[M] (K ↦ K^{1 - z} / (1 - z)) N`
   within `principalEMConstant z * N^{-Re z}` uniformly across all primes `p`, `N ≥ p`, and `M : ℕ`.

3. **Zero-blind pole-drift divergence of un-subtracted `periodicEulerPartialSum 1_p` and `O_w(p^{-1/2})`
   zero-locus collapse of the pole-subtracted principal Vaughan–Euler defect
   (`poleSubtractedPrincipalEulerSum`, `norm_periodicEulerPartialSum_principal_prime_diverges_even_at_zero`,
   `norm_vaughanEulerDefect_principal_prime_sub_pole_term_le_at_zeta_zero`)**:
   at linear cutoff `N = max 2 ⌈4 ‖1 - w‖⌉₊ · p M + p - 1` and `M = vaughanDispersionOrder p (1 - conj w)`,
   `‖periodicEulerPartialSum 1_p N M w‖ → +∞` and strictly beats `periodicEulerTailBound p N M w`
   for all sufficiently large primes `p` **even when `ζ(w) = 0`** (where `1_p.LFunction w = 0`),
   whereas subtracting the explicit zero-frequency pole drift collapses `vaughanEulerDefect 1_p D N M w`
   at any right-strip zero `ζ(w) = 0` (`1 / 2 ≤ Re w < 1`, `D = ⌊p^{(2 Re w - 1) / 2}⌋₊`, `N ≥ p`)
   to `1 - ((p - 1) / p) M_{D, 1_p}(w) (strideMean p 1)^[M] (K ↦ K^{1 - w} / (1 - w)) N` within
   `principalEMConstant w * p^{-1/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped Topology ComplexConjugate BigOperators

/-! ### Part 1: Uncentered Reduced-Progression `ℓ²`, `ℓ^∞`, and Mean Power Saving -/

/-- **Full character second moment (retaining `χ = 1`) and uncentered reduced-progression `ℓ²`
power cancellation across all `0 < Re s < 1 / 2` and all `Im s ∈ ℝ`:**
without subtracting `residueProgressionMean`, at `q = n + 1 ≥ 2`, `D = ⌊q^{(1 - 2 Re s) / 2}⌋₊`,
`M = vaughanDispersionOrder q s`, and `N = 2 q M + q - 1`,
`∑_{u ∈ (ZMod q)ˣ} ‖residueProgressionDefect n D N M (1 - conj s) u‖² ≤ residueProgressionVarianceConstant s * q^{-(1 - 2 Re s)^2 / 4}`. -/
theorem sum_normSq_all_vaughanEulerDefect_and_uncentered_progression_le_rpow
    {s : ℂ} (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    let q := n + 1
    let D := ⌊(q : ℝ) ^ ((1 - 2 * s.re) / 2)⌋₊
    let M := vaughanDispersionOrder q s
    let N := 2 * q * M + q - 1
    (∑ χ : DirichletCharacter ℂ (n + 1),
        ‖vaughanEulerDefect χ D N M (1 - conj s)‖ ^ (2 : ℕ)) ≤
      ((n + 1).totient : ℝ) *
        (residueProgressionVarianceConstant s *
          ((n + 1 : ℕ) : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4))) ∧
    (∑ u : (ZMod (n + 1))ˣ,
        ‖residueProgressionDefect n D N M (1 - conj s) u‖ ^ (2 : ℕ)) ≤
      residueProgressionVarianceConstant s *
        ((n + 1 : ℕ) : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4)) := by
  classical
  dsimp only
  set q := n + 1
  have hq : 2 ≤ q := by dsimp only [q]; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ q)
  have hδ_pos : 0 < 1 - 2 * s.re := by linarith only [hhi]
  have hK_pos : 0 < 1 - (2 : ℝ) ^ (-(1 - 2 * s.re)) := by
    have hr := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (by linarith only [hδ_pos] : -(1 - 2 * s.re) < 0)
    linarith only [hr]
  have hq_δ2_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 - 2 * s.re) / 2) :=
    Real.one_le_rpow hq_ge1 (by linarith only [hδ_pos])
  have hq_δ2_le_q : (q : ℝ) ^ ((1 - 2 * s.re) / 2) ≤ (q : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith only [hs0])).trans_eq (Real.rpow_one _)
  set D := ⌊(q : ℝ) ^ ((1 - 2 * s.re) / 2)⌋₊
  set M := vaughanDispersionOrder q s
  set N := 2 * q * M + q - 1
  have hD1 : 1 ≤ D := Nat.le_floor (by exact_mod_cast hq_δ2_ge1)
  have hDq : D ≤ q := Nat.floor_le_of_le hq_δ2_le_q
  have hNq : q ≤ N := by
    have hM1 : 1 ≤ M := by dsimp only [M, vaughanDispersionOrder]; omega
    have hqM : 2 ≤ 2 * q * M := by nlinarith only [hq, hM1]
    dsimp only [N]; omega
  have hw_re : (1 - conj s).re = 1 - s.re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
  have h2w_sub1 : 2 * (1 - conj s).re - 1 = 1 - 2 * s.re := by rw [hw_re]; ring
  have hsecond := sum_normSq_vaughanEulerDefect_le (q := q) (D := D) (N := N) (M := M)
    hq hD1 hDq hNq (w := 1 - conj s) (by rw [hw_re]; linarith only [hhi])
  rw [h2w_sub1] at hsecond
  set M₀ : ℝ := (⌈|s.im|⌉₊ : ℝ) + 21 + 2 * (⌈4 / s.re⌉₊ : ℝ)
  have hM₀_ge1 : (1 : ℝ) ≤ M₀ := by
    dsimp only [M₀]
    linarith [Nat.cast_nonneg (α := ℝ) ⌈|s.im|⌉₊, Nat.cast_nonneg (α := ℝ) ⌈4 / s.re⌉₊]
  set η : ℝ := (1 - 2 * s.re) ^ (2 : ℕ) / 16
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hlog_q_eta : Real.log (q : ℝ) ≤ (q : ℝ) ^ η / η := by
    have hexp := Real.add_one_le_exp (Real.log (q : ℝ) * η)
    rw [← Real.rpow_def_of_pos hq_pos] at hexp
    rw [le_div_iff₀ hη_pos]
    linarith only [hexp]
  have hq_eta_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ η := Real.one_le_rpow hq_ge1 hη_pos.le
  have hM_add1_rpow : (M : ℝ) + 1 ≤ (M₀ + 20 / η) * (q : ℝ) ^ η := by
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp2 := Real.add_one_le_exp (-Real.log 2)
      rw [Real.exp_neg, Real.exp_log zero_lt_two, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hexp2
      linarith only [hexp2]
    have hlog2_q : (Nat.log 2 q : ℝ) ≤ 2 * Real.log (q : ℝ) := by
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 q) ≤ (q : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog_le
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 q)]
    have hM_eq : (M : ℝ) + 1 = M₀ + 10 * (Nat.log 2 q : ℝ) := by
      dsimp only [M, M₀, vaughanDispersionOrder]; push_cast; ring
    rw [hM_eq]
    calc M₀ + 10 * (Nat.log 2 q : ℝ)
        ≤ M₀ + 20 * Real.log (q : ℝ) := by linarith only [hlog2_q]
      _ ≤ M₀ * (q : ℝ) ^ η + 20 * ((q : ℝ) ^ η / η) :=
          add_le_add (le_mul_of_one_le_right (by linarith only [hM₀_ge1]) hq_eta_ge1)
            (mul_le_mul_of_nonneg_left hlog_q_eta (by norm_num))
      _ = (M₀ + 20 / η) * (q : ℝ) ^ η := by ring
  have hlin_hor : (N + M * (q - 1) : ℕ) ≤ 3 * q * (M + 1) := by
    calc (2 * q * M + q - 1) + M * (q - 1)
        ≤ (2 * q * M + q) + M * q :=
          Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left M (Nat.sub_le q 1))
      _ ≤ (2 * q * M + q) + M * q + 2 * q := Nat.le_add_right _ _
      _ = 3 * q * (M + 1) := by ring
  have hhor_r : ((N + M * (q - 1) : ℕ) : ℝ) ≤ 3 * (q : ℝ) * ((M : ℝ) + 1) :=
    (show ((N + M * (q - 1) : ℕ) : ℝ) ≤ ((3 * q * (M + 1) : ℕ) : ℝ) by
      exact_mod_cast hlin_hor).trans_eq (by push_cast; ring)
  have hinv_cube : (_root_.RHTower.Sieve.invSum (D * (N + M * (q - 1)))) ^ (3 : ℕ) ≤
      (1 + Real.log (3 * M₀) + 3 / η) ^ (3 : ℕ) * (q : ℝ) ^ (3 * η) := by
    have hL_ge1 : 1 ≤ D * (N + M * (q - 1)) := Nat.mul_pos hD1 (by omega)
    have hM_mul_q : (M : ℝ) + 1 ≤ M₀ * (q : ℝ) := by
      have hnat_le : (Nat.log 2 q : ℝ) + 1 ≤ (q : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega : q ≠ 0))
      have hM_eq2 : (M : ℝ) + 1 = (M₀ - 10) + 10 * ((Nat.log 2 q : ℝ) + 1) := by
        dsimp only [M, M₀, vaughanDispersionOrder]; push_cast; ring
      have hpos_c : 0 ≤ M₀ - 10 := by
        dsimp only [M₀]
        linarith [Nat.cast_nonneg (α := ℝ) ⌈|s.im|⌉₊, Nat.cast_nonneg (α := ℝ) ⌈4 / s.re⌉₊]
      rw [hM_eq2]
      nlinarith only [hq_ge1, hnat_le, hpos_c]
    have hL_le : ((D * (N + M * (q - 1)) : ℕ) : ℝ) ≤ 3 * M₀ * (q : ℝ) ^ (3 : ℕ) := by
      calc ((D * (N + M * (q - 1)) : ℕ) : ℝ)
          = (D : ℝ) * ((N + M * (q - 1) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (q : ℝ) * (3 * (q : ℝ) * ((M : ℝ) + 1)) :=
            mul_le_mul (Nat.cast_le.mpr hDq) hhor_r (Nat.cast_nonneg _) hq_pos.le
        _ ≤ (q : ℝ) * (3 * (q : ℝ) * (M₀ * (q : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hM_mul_q (by positivity)) hq_pos.le
        _ = 3 * M₀ * (q : ℝ) ^ (3 : ℕ) := by ring
    have h1 := _root_.RHTower.Sieve.invSum_le_one_add_log hL_ge1
    have hlog_L : Real.log ((D * (N + M * (q - 1)) : ℕ) : ℝ) ≤
        Real.log (3 * M₀) + 3 * Real.log (q : ℝ) := by
      calc Real.log ((D * (N + M * (q - 1)) : ℕ) : ℝ)
          ≤ Real.log (3 * M₀ * (q : ℝ) ^ (3 : ℕ)) :=
            Real.log_le_log (Nat.cast_pos.mpr hL_ge1) hL_le
        _ = Real.log (3 * M₀) + Real.log ((q : ℝ) ^ (3 : ℕ)) :=
            Real.log_mul (by linarith only [hM₀_ge1]) (by positivity)
        _ = Real.log (3 * M₀) + 3 * Real.log (q : ℝ) := by rw [Real.log_pow]; ring
    have hconst_nn : 0 ≤ 1 + Real.log (3 * M₀) := by
      linarith [Real.log_nonneg (show 1 ≤ 3 * M₀ by linarith only [hM₀_ge1])]
    have hinv_le : _root_.RHTower.Sieve.invSum (D * (N + M * (q - 1))) ≤
        (1 + Real.log (3 * M₀) + 3 / η) * (q : ℝ) ^ η := by
      calc _root_.RHTower.Sieve.invSum (D * (N + M * (q - 1)))
          ≤ (1 + Real.log (3 * M₀)) + 3 * Real.log (q : ℝ) := by linarith only [h1, hlog_L]
        _ ≤ (1 + Real.log (3 * M₀)) * (q : ℝ) ^ η + 3 * ((q : ℝ) ^ η / η) :=
            add_le_add (le_mul_of_one_le_right hconst_nn hq_eta_ge1)
              (mul_le_mul_of_nonneg_left hlog_q_eta (by norm_num))
        _ = (1 + Real.log (3 * M₀) + 3 / η) * (q : ℝ) ^ η := by ring
    calc (_root_.RHTower.Sieve.invSum (D * (N + M * (q - 1)))) ^ (3 : ℕ)
        ≤ ((1 + Real.log (3 * M₀) + 3 / η) * (q : ℝ) ^ η) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (_root_.RHTower.Sieve.invSum_nonneg _) hinv_le 3
      _ = (1 + Real.log (3 * M₀) + 3 / η) ^ (3 : ℕ) * (q : ℝ) ^ (3 * η) := by
          rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ η) 3, ← Real.rpow_mul hq_pos.le]
          congr 2; push_cast; ring
  have hocc_le : 2 * (D : ℝ) ^ (-(1 - 2 * s.re)) +
        (((D * (N + M * (q - 1)) : ℕ) : ℝ) / (q : ℝ) + 1) * (q : ℝ) ^ (-(1 - 2 * s.re)) ≤
      (2 * (2 : ℝ) ^ (1 - 2 * s.re) + 4 * (M₀ + 20 / η)) *
        (q : ℝ) ^ (η - (1 - 2 * s.re) ^ (2 : ℕ) / 2) := by
    have hD_le_rpow : (D : ℝ) ≤ (q : ℝ) ^ ((1 - 2 * s.re) / 2) := Nat.floor_le (by positivity)
    have hD_ge_half : (q : ℝ) ^ ((1 - 2 * s.re) / 2) / 2 ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((q : ℝ) ^ ((1 - 2 * s.re) / 2))
      have h1D : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
      linarith only [hlt, h1D]
    have hD_neg : (D : ℝ) ^ (-(1 - 2 * s.re)) ≤
        (2 : ℝ) ^ (1 - 2 * s.re) * (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 2)) := by
      calc (D : ℝ) ^ (-(1 - 2 * s.re))
          ≤ ((q : ℝ) ^ ((1 - 2 * s.re) / 2) / 2) ^ (-(1 - 2 * s.re)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hD_ge_half (by linarith only [hδ_pos])
        _ = ((q : ℝ) ^ ((1 - 2 * s.re) / 2) * (2 : ℝ)⁻¹) ^ (-(1 - 2 * s.re)) := by
            rw [div_eq_mul_inv]
        _ = ((q : ℝ) ^ ((1 - 2 * s.re) / 2)) ^ (-(1 - 2 * s.re)) *
              ((2 : ℝ)⁻¹) ^ (-(1 - 2 * s.re)) := Real.mul_rpow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (1 - 2 * s.re) * (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 2)) := by
            rw [← Real.rpow_mul hq_pos.le, Real.inv_rpow zero_le_two,
              Real.rpow_neg zero_le_two, inv_inv]
            have hexp : (1 - 2 * s.re) / 2 * -(1 - 2 * s.re) =
                -((1 - 2 * s.re) ^ (2 : ℕ) / 2) := by ring
            rw [hexp]; ring
    have hdiv_le : ((D * (N + M * (q - 1)) : ℕ) : ℝ) / (q : ℝ) ≤
        3 * (q : ℝ) ^ ((1 - 2 * s.re) / 2) * ((M : ℝ) + 1) := by
      rw [div_le_iff₀ hq_pos]
      calc ((D * (N + M * (q - 1)) : ℕ) : ℝ)
          = (D : ℝ) * ((N + M * (q - 1) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (q : ℝ) ^ ((1 - 2 * s.re) / 2) * (3 * (q : ℝ) * ((M : ℝ) + 1)) :=
            mul_le_mul hD_le_rpow hhor_r (Nat.cast_nonneg _) (by positivity)
        _ = 3 * (q : ℝ) ^ ((1 - 2 * s.re) / 2) * ((M : ℝ) + 1) * (q : ℝ) := by ring
    have h1_le : (1 : ℝ) ≤ (q : ℝ) ^ ((1 - 2 * s.re) / 2) * ((M : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have hLq : ((D * (N + M * (q - 1)) : ℕ) : ℝ) / (q : ℝ) + 1 ≤
        4 * (q : ℝ) ^ ((1 - 2 * s.re) / 2) * ((M : ℝ) + 1) := by linarith only [hdiv_le, h1_le]
    have hocc2 : (((D * (N + M * (q - 1)) : ℕ) : ℝ) / (q : ℝ) + 1) * (q : ℝ) ^ (-(1 - 2 * s.re)) ≤
        4 * (M₀ + 20 / η) * (q : ℝ) ^ (η - (1 - 2 * s.re) / 2) := by
      calc (((D * (N + M * (q - 1)) : ℕ) : ℝ) / (q : ℝ) + 1) * (q : ℝ) ^ (-(1 - 2 * s.re))
          ≤ (4 * (q : ℝ) ^ ((1 - 2 * s.re) / 2) * ((M : ℝ) + 1)) *
              (q : ℝ) ^ (-(1 - 2 * s.re)) :=
            mul_le_mul_of_nonneg_right hLq (Real.rpow_nonneg hq_pos.le _)
        _ ≤ (4 * (q : ℝ) ^ ((1 - 2 * s.re) / 2) * ((M₀ + 20 / η) * (q : ℝ) ^ η)) *
              (q : ℝ) ^ (-(1 - 2 * s.re)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_add1_rpow (by positivity))
              (Real.rpow_nonneg hq_pos.le _)
        _ = 4 * (M₀ + 20 / η) *
              ((q : ℝ) ^ ((1 - 2 * s.re) / 2) * (q : ℝ) ^ η *
                (q : ℝ) ^ (-(1 - 2 * s.re))) := by ring
        _ = 4 * (M₀ + 20 / η) * (q : ℝ) ^ (η - (1 - 2 * s.re) / 2) := by
            rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 2; ring
    have hD_eta_le : (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 2)) ≤
        (q : ℝ) ^ (η - (1 - 2 * s.re) ^ (2 : ℕ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith only [hη_pos])
    have hsq_le : (1 - 2 * s.re) ^ (2 : ℕ) ≤ 1 - 2 * s.re := by
      nlinarith [show 1 - 2 * s.re < 1 by linarith only [hs0]]
    have hq_exp_cmp : (q : ℝ) ^ (η - (1 - 2 * s.re) / 2) ≤
        (q : ℝ) ^ (η - (1 - 2 * s.re) ^ (2 : ℕ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith only [hsq_le])
    have ht1 : 2 * (D : ℝ) ^ (-(1 - 2 * s.re)) ≤
        2 * (2 : ℝ) ^ (1 - 2 * s.re) * (q : ℝ) ^ (η - (1 - 2 * s.re) ^ (2 : ℕ) / 2) := by
      calc 2 * (D : ℝ) ^ (-(1 - 2 * s.re))
          ≤ 2 * ((2 : ℝ) ^ (1 - 2 * s.re) * (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 2))) :=
            mul_le_mul_of_nonneg_left hD_neg zero_le_two
        _ ≤ 2 * (2 : ℝ) ^ (1 - 2 * s.re) * (q : ℝ) ^ (η - (1 - 2 * s.re) ^ (2 : ℕ) / 2) := by
            have := mul_le_mul_of_nonneg_left hD_eta_le
              (show 0 ≤ 2 * (2 : ℝ) ^ (1 - 2 * s.re) by positivity)
            linarith only [this]
    have hcoef2_nn : 0 ≤ 4 * (M₀ + 20 / η) := by
      have hd_pos : 0 < 20 / η := div_pos (by norm_num) hη_pos
      linarith only [hM₀_ge1, hd_pos]
    have ht2 := hocc2.trans (mul_le_mul_of_nonneg_left hq_exp_cmp hcoef2_nn)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hS₁_nn : 0 ≤ 2 * (D : ℝ) ^ (-(1 - 2 * s.re)) +
      (((D * (N + M * (q - 1)) : ℕ) : ℝ) / (q : ℝ) + 1) * (q : ℝ) ^ (-(1 - 2 * s.re)) :=
    add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (mul_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) hq_pos.le) zero_le_one)
        (Real.rpow_nonneg hq_pos.le _))
  have htot_pos : (0 : ℝ) < ((n + 1).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hchar_bd :
      (∑ χ : DirichletCharacter ℂ (n + 1),
        ‖vaughanEulerDefect χ D N M (1 - conj s)‖ ^ (2 : ℕ)) ≤
      ((n + 1).totient : ℝ) *
        (residueProgressionVarianceConstant s *
          (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4))) := by
    calc (∑ χ : DirichletCharacter ℂ (n + 1),
            ‖vaughanEulerDefect χ D N M (1 - conj s)‖ ^ (2 : ℕ))
        ≤ (q.totient : ℝ) * (4 / (1 - (2 : ℝ) ^ (-(1 - 2 * s.re)))) *
            (_root_.RHTower.Sieve.invSum (D * (N + M * (q - 1)))) ^ (3 : ℕ) *
            (2 * (D : ℝ) ^ (-(1 - 2 * s.re)) +
              (((D * (N + M * (q - 1)) : ℕ) : ℝ) / (q : ℝ) + 1) * (q : ℝ) ^ (-(1 - 2 * s.re))) :=
          hsecond
      _ ≤ (q.totient : ℝ) * (4 / (1 - (2 : ℝ) ^ (-(1 - 2 * s.re)))) *
            ((1 + Real.log (3 * M₀) + 3 / η) ^ (3 : ℕ) * (q : ℝ) ^ (3 * η)) *
            ((2 * (2 : ℝ) ^ (1 - 2 * s.re) + 4 * (M₀ + 20 / η)) *
              (q : ℝ) ^ (η - (1 - 2 * s.re) ^ (2 : ℕ) / 2)) := by
          have hAK_nn : 0 ≤ (q.totient : ℝ) * (4 / (1 - (2 : ℝ) ^ (-(1 - 2 * s.re)))) :=
            mul_nonneg htot_pos.le (div_nonneg (by norm_num) hK_pos.le)
          have hI₂_nn : 0 ≤ (1 + Real.log (3 * M₀) + 3 / η) ^ (3 : ℕ) * (q : ℝ) ^ (3 * η) :=
            (pow_nonneg (_root_.RHTower.Sieve.invSum_nonneg _) 3).trans hinv_cube
          exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_cube hAK_nn) hocc_le hS₁_nn
            (mul_nonneg hAK_nn hI₂_nn)
      _ = ((n + 1).totient : ℝ) *
            (residueProgressionVarianceConstant s *
              ((q : ℝ) ^ (3 * η) * (q : ℝ) ^ (η - (1 - 2 * s.re) ^ (2 : ℕ) / 2))) := by
          unfold residueProgressionVarianceConstant
          dsimp only [q, M₀, η]
          ring
      _ = ((n + 1).totient : ℝ) *
            (residueProgressionVarianceConstant s *
              (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4))) := by
          rw [← Real.rpow_add hq_pos]
          congr 3
          dsimp only [η]; ring
  have hparseval := totient_mul_sum_normSq_residueProgressionDefect_eq_parseval
    (M := M) hn hD1 (hDq.trans hNq) (1 - conj s)
  rw [Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (n + 1) => ‖vaughanEulerDefect χ D N M (1 - conj s)‖ ^ 2)
    (Finset.mem_univ (1 : DirichletCharacter ℂ (n + 1)))] at hparseval
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hN_eq : D * (N + M * n) = D * (N + M * (q - 1)) := by dsimp only [q]; rw [hsub]
  refine ⟨hchar_bd, le_of_mul_le_mul_left ?_ htot_pos⟩
  rwa [hparseval]

/-- **Uniform `ℓ^∞` decay on every reduced progression and `φ(q)^{-1/2}`-enhanced decay on
`residueProgressionMean` across all `0 < Re s < 1 / 2`:**
every individual progression `u ∈ (ZMod (n + 1))ˣ` decays by `q^{-(1 - 2 Re s)^2 / 8}`, while
`residueProgressionMean` gains an extra `((n + 1).totient : ℝ)^{-1/2}` factor. -/
theorem norm_residueProgressionDefect_and_mean_le_rpow
    {s : ℂ} (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    let q := n + 1
    let D := ⌊(q : ℝ) ^ ((1 - 2 * s.re) / 2)⌋₊
    let M := vaughanDispersionOrder q s
    let N := 2 * q * M + q - 1
    (∀ u : (ZMod (n + 1))ˣ,
      ‖residueProgressionDefect n D N M (1 - conj s) u‖ ≤
        Real.sqrt (residueProgressionVarianceConstant s) *
          ((n + 1 : ℕ) : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 8))) ∧
    ‖residueProgressionMean n D N M (1 - conj s)‖ ≤
      Real.sqrt (residueProgressionVarianceConstant s / ((n + 1).totient : ℝ)) *
        ((n + 1 : ℕ) : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 8)) := by
  classical
  dsimp only
  obtain ⟨hchar, hprog⟩ :=
    sum_normSq_all_vaughanEulerDefect_and_uncentered_progression_le_rpow hs0 hhi hn
  set q := n + 1
  set D := ⌊(q : ℝ) ^ ((1 - 2 * s.re) / 2)⌋₊
  set M := vaughanDispersionOrder q s
  set N := 2 * q * M + q - 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by dsimp only [q]; omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by dsimp only [q]; omega)
  have hC_pos : 0 < residueProgressionVarianceConstant s :=
    residueProgressionVarianceConstant_pos hhi
  have htot_pos : (0 : ℝ) < ((n + 1).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hsqrt_pow :
      Real.sqrt ((q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4))) =
        (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 8)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  refine ⟨fun u => ?_, ?_⟩
  · have hu_sq : ‖residueProgressionDefect n D N M (1 - conj s) u‖ ^ (2 : ℕ) ≤
        residueProgressionVarianceConstant s *
          (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4)) :=
      (Finset.single_le_sum
        (f := fun v : (ZMod (n + 1))ˣ =>
          ‖residueProgressionDefect n D N M (1 - conj s) v‖ ^ (2 : ℕ))
        (fun _ _ => sq_nonneg _) (Finset.mem_univ u)).trans hprog
    have hsq := Real.sqrt_le_sqrt hu_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC_pos.le, hsqrt_pow] at hsq
  · have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 - 2 * s.re) / 2) :=
        Real.one_le_rpow hq_ge1 (by linarith only [hhi])
      exact Nat.le_floor (by exact_mod_cast h1)
    have hDN : D ≤ N := by
      have hDq : D ≤ q := Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith only [hs0])).trans_eq
          (Real.rpow_one _))
      have hM1 : 1 ≤ M := by dsimp only [M, vaughanDispersionOrder]; omega
      have hq2 : 2 ≤ q := by dsimp only [q]; omega
      have hqM : 2 ≤ 2 * q * M := by nlinarith only [hq2, hM1]
      exact hDq.trans (by dsimp only [N]; omega)
    have hmean_eq : residueProgressionMean n D N M (1 - conj s) =
        (((n + 1).totient : ℂ))⁻¹ *
          vaughanEulerDefect (1 : DirichletCharacter ℂ (n + 1)) D N M (1 - conj s) := by
      unfold residueProgressionMean
      rw [sum_residueProgressionDefect_eq_principal_vaughanEulerDefect hn hD1 hDN (1 - conj s)]
    have h1_sq : ‖vaughanEulerDefect (1 : DirichletCharacter ℂ (n + 1)) D N M (1 - conj s)‖ ^ (2 : ℕ) ≤
        ((n + 1).totient : ℝ) *
          (residueProgressionVarianceConstant s *
            (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4))) :=
      (Finset.single_le_sum
        (f := fun χ : DirichletCharacter ℂ (n + 1) =>
          ‖vaughanEulerDefect χ D N M (1 - conj s)‖ ^ (2 : ℕ))
        (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (1 : DirichletCharacter ℂ (n + 1)))).trans hchar
    have hmean_sq : ‖residueProgressionMean n D N M (1 - conj s)‖ ^ (2 : ℕ) ≤
        (residueProgressionVarianceConstant s / ((n + 1).totient : ℝ)) *
          (q : ℝ) ^ (-((1 - 2 * s.re) ^ (2 : ℕ) / 4)) := by
      rw [hmean_eq, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      have hdiv := mul_le_mul_of_nonneg_left h1_sq (inv_nonneg.mpr (sq_nonneg ((n + 1).totient : ℝ)))
      refine hdiv.trans_eq ?_
      field_simp [htot_pos.ne']
    have hsq := Real.sqrt_le_sqrt hmean_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg hC_pos.le htot_pos.le),
      hsqrt_pow] at hsq

/-! ### Part 2: Exact Prime-Modulus Principal Periodic-Euler Pole-Drift Law -/

/-- **Exact prime-modulus sieve identity for `charPartialSum` of the principal character:**
for every prime `p`, every cutoff `K : ℕ`, and every `z : ℂ`,
`charPartialSum (1 : DirichletCharacter ℂ p) z K = dirichletPoly K z - p^{-z} dirichletPoly (K / p) z`. -/
theorem charPartialSum_principal_prime_eq {p : ℕ} (hp : p.Prime) (z : ℂ) (K : ℕ) :
    charPartialSum (1 : DirichletCharacter ℂ p) z K =
      _root_.RHTower.dirichletPoly K z -
        (p : ℂ) ^ (-z) * _root_.RHTower.dirichletPoly (K / p) z := by
  haveI : Fact (1 < p) := ⟨hp.one_lt⟩
  have hpt : ∀ m : ℕ,
      (1 : DirichletCharacter ℂ p) (m : ZMod p) * (m : ℂ) ^ (-z) +
        (if p ∣ m then (m : ℂ) ^ (-z) else 0) = (m : ℂ) ^ (-z) := fun m => by
    by_cases hd : p ∣ m
    · rw [if_pos hd]
      obtain ⟨r, rfl⟩ := hd
      have h0 : (((p * r : ℕ) : ZMod p)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [h0, MulChar.map_nonunit _ not_isUnit_zero, zero_mul, zero_add]
    · rw [if_neg hd, add_zero]
      have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
      have hu : IsUnit (m : ZMod p) := (ZMod.isUnit_iff_coprime m p).mpr hcop
      rw [MulChar.one_apply hu, one_mul]
  have hsum_add :
      charPartialSum (1 : DirichletCharacter ℂ p) z K +
        (∑ m ∈ (Finset.Icc 1 K).filter (fun m => p ∣ m), (m : ℂ) ^ (-z)) =
      _root_.RHTower.dirichletPoly K z := by
    unfold charPartialSum _root_.RHTower.dirichletPoly
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hpt m
  have hmult_eq :
      (∑ m ∈ (Finset.Icc 1 K).filter (fun m => p ∣ m), (m : ℂ) ^ (-z)) =
        (p : ℂ) ^ (-z) * _root_.RHTower.dirichletPoly (K / p) z := by
    unfold _root_.RHTower.dirichletPoly
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (fun r => p * r) (fun m => m / p) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr1, hrK⟩ := Finset.mem_Icc.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hr1, ?_⟩,
        dvd_mul_right p r⟩
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hrK
    · intro m hm
      obtain ⟨hmI, ⟨r, rfl⟩⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hmI
      rw [Nat.mul_div_cancel_left r hp.pos]
      have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos (dvd_mul_left r p) hm1
      exact Finset.mem_Icc.mpr ⟨hr1, (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])⟩
    · intro r _; exact Nat.mul_div_cancel_left r hp.pos
    · intro m hm
      obtain ⟨_, ⟨r, rfl⟩⟩ := Finset.mem_filter.mp hm
      rw [Nat.mul_div_cancel_left r hp.pos]
    · intro r _
      rw [show ((p * r : ℕ) : ℂ) = ((p : ℝ) : ℂ) * ((r : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg r)]
      norm_cast
  rw [hmult_eq] at hsum_add
  linear_combination hsum_add

/-- Explicit prime-independent Euler–Maclaurin remainder constant for the principal character. -/
def principalEMConstant (z : ℂ) : ℝ :=
  (‖z‖ / z.re) * (1 + (2 : ℝ) ^ z.re) + (2 : ℝ) ^ z.re

theorem principalEMConstant_pos {z : ℂ} (hz0 : 0 < z.re) : 0 < principalEMConstant z := by
  unfold principalEMConstant
  have h2 : 0 < (2 : ℝ) ^ z.re := Real.rpow_pos_of_pos zero_lt_two _
  have hz_ne0 : z ≠ 0 := fun h => hz0.ne' (by rw [h, Complex.zero_re])
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne0
  positivity

private lemma norm_cpow_one_sub_div_sub_le
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    ‖((b : ℂ) ^ (1 - z) - (a : ℂ) ^ (1 - z)) / (1 - z)‖ ≤ (b - a) * a ^ (-z.re) := by
  have hnotin : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; intro h; linarith [h.1]
  have hr1 : (-z : ℂ) ≠ -1 := fun h => hz1 (neg_inj.mp h)
  have hint : ∫ x : ℝ in a..b, (x : ℂ) ^ (-z) =
      ((b : ℂ) ^ (1 - z) - (a : ℂ) ^ (1 - z)) / (1 - z) := by
    rw [integral_cpow (Or.inr ⟨hr1, hnotin⟩), show (-z + 1 : ℂ) = 1 - z by ring]
  rw [← hint]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := a ^ (-z.re)) (f := fun x : ℝ => (x : ℂ) ^ (-z)) (a := a) (b := b) ?_
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm (a ^ (-z.re))] using hb
  · intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hx0 : 0 < x := lt_trans ha hx.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re]
    exact Real.rpow_le_rpow_of_nonpos ha hx.1.le (by linarith)

private lemma div_two_mul_le_nat_div_prime {K p : ℕ} (hp : 1 ≤ p) (hpK : p ≤ K) :
    (K : ℝ) / (2 * (p : ℝ)) ≤ ((K / p : ℕ) : ℝ) := by
  have hq1 : 1 ≤ K / p := (Nat.le_div_iff_mul_le hp).mpr (by rwa [one_mul])
  have hlt : K < 2 * p * (K / p) := by
    have hdiv := Nat.div_add_mod K p
    have hmod : K % p < p := Nat.mod_lt K hp
    have hp_le : p ≤ p * (K / p) := Nat.le_mul_of_pos_right p hq1
    rw [mul_assoc, two_mul]
    linarith
  have hle_r : (K : ℝ) ≤ (2 * (p : ℝ)) * ((K / p : ℕ) : ℝ) := by exact_mod_cast hlt.le
  exact (div_le_iff₀ (by positivity : 0 < 2 * (p : ℝ))).mpr (by linarith)

/-- **Uniform first-order Euler–Maclaurin decomposition of `charPartialSum (1 : DirichletCharacter ℂ p)`:**
for every prime `p`, every `K ≥ p`, and every `z` with `0 < Re z` and `z ≠ 1`,
`charPartialSum 1_p z K = (1 - p^{-z}) ζ(z) + ((p - 1) / p) K^{1 - z} / (1 - z) + O_z(K^{-Re z})`
with error bounded uniformly by `principalEMConstant z * K^{-Re z}`. -/
theorem norm_charPartialSum_principal_prime_sub_zeta_add_pole_le
    {p : ℕ} (hp : p.Prime) {K : ℕ} (hpK : p ≤ K)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    ‖charPartialSum (1 : DirichletCharacter ℂ p) z K -
        ((1 - (p : ℂ) ^ (-z)) * riemannZeta z +
          (((p - 1 : ℕ) : ℂ) / (p : ℂ)) * ((K : ℂ) ^ (1 - z) / (1 - z)))‖ ≤
      principalEMConstant z * (K : ℝ) ^ (-z.re) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hK1 : 1 ≤ K := hp1.trans hpK
  have hq1 : 1 ≤ K / p := (Nat.le_div_iff_mul_le hp1).mpr (by rwa [one_mul])
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hq_pos : (0 : ℝ) < ((K / p : ℕ) : ℝ) := Nat.cast_pos.mpr hq1
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hem_eq : ∀ L : ℕ,
      _root_.RHTower.dirichletPoly L z - (riemannZeta z + (L : ℂ) ^ (1 - z) / (1 - z)) =
        _root_.RHTower.emCarrier L z - riemannZeta z := fun L => by
    unfold _root_.RHTower.emCarrier _root_.RHTower.emPole
    have hdiv : (L : ℂ) ^ (1 - z) / (z - 1) = -((L : ℂ) ^ (1 - z) / (1 - z)) := by
      rw [show (z - 1 : ℂ) = -(1 - z) by ring, div_neg]
    rw [hdiv]
    ring
  have hb1 : ‖_root_.RHTower.dirichletPoly K z -
      (riemannZeta z + (K : ℂ) ^ (1 - z) / (1 - z))‖ ≤
      (‖z‖ / z.re) * (K : ℝ) ^ (-z.re) := by
    rw [hem_eq K, norm_sub_rev, div_mul_eq_mul_div]
    exact _root_.RHTower.zeta_sub_emCarrier_norm_le hK1 hz0 hz1
  have hq_rpow : (p : ℝ) ^ (-z.re) * ((K / p : ℕ) : ℝ) ^ (-z.re) ≤
      (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) := by
    have h1 : ((K / p : ℕ) : ℝ) ^ (-z.re) ≤ ((K : ℝ) / (2 * (p : ℝ))) ^ (-z.re) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hK_pos (by positivity))
        (div_two_mul_le_nat_div_prime hp1 hpK) (by linarith)
    calc (p : ℝ) ^ (-z.re) * ((K / p : ℕ) : ℝ) ^ (-z.re)
        ≤ (p : ℝ) ^ (-z.re) * ((K : ℝ) / (2 * (p : ℝ))) ^ (-z.re) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hp_pos.le _)
      _ = (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) := by
          rw [Real.div_rpow hK_pos.le (by positivity : 0 ≤ 2 * (p : ℝ)),
            Real.mul_rpow zero_le_two hp_pos.le, div_eq_mul_inv, mul_inv,
            ← Real.rpow_neg zero_le_two, neg_neg]
          have hpc : (p : ℝ) ^ (-z.re) * ((p : ℝ) ^ (-z.re))⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hp_pos _).ne'
          calc (p : ℝ) ^ (-z.re) * ((K : ℝ) ^ (-z.re) * ((2 : ℝ) ^ z.re * ((p : ℝ) ^ (-z.re))⁻¹))
              = ((p : ℝ) ^ (-z.re) * ((p : ℝ) ^ (-z.re))⁻¹) * ((2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re)) := by
                ring
            _ = (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) := by rw [hpc, one_mul]
  have hp_norm : ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  have hb2 : ‖(p : ℂ) ^ (-z) *
        (_root_.RHTower.dirichletPoly (K / p) z -
          (riemannZeta z + ((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z)))‖ ≤
      (‖z‖ / z.re) * (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) := by
    rw [norm_mul, hp_norm, hem_eq (K / p), norm_sub_rev]
    have h0 := _root_.RHTower.zeta_sub_emCarrier_norm_le hq1 hz0 hz1
    rw [← div_mul_eq_mul_div] at h0
    calc (p : ℝ) ^ (-z.re) * ‖riemannZeta z - _root_.RHTower.emCarrier (K / p) z‖
        ≤ (p : ℝ) ^ (-z.re) * ((‖z‖ / z.re) * ((K / p : ℕ) : ℝ) ^ (-z.re)) :=
          mul_le_mul_of_nonneg_left h0 (Real.rpow_nonneg hp_pos.le _)
      _ = (‖z‖ / z.re) * ((p : ℝ) ^ (-z.re) * ((K / p : ℕ) : ℝ) ^ (-z.re)) := by ring
      _ ≤ (‖z‖ / z.re) * ((2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re)) :=
          mul_le_mul_of_nonneg_left hq_rpow (by positivity)
      _ = (‖z‖ / z.re) * (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) := by ring
  have hKp_scale : (p : ℂ) ^ (-z) * (((K : ℝ) / (p : ℝ) : ℝ) : ℂ) ^ (1 - z) =
      ((p : ℂ)⁻¹) * (K : ℂ) ^ (1 - z) := by
    have hdiv_pos : 0 < (K : ℝ) / (p : ℝ) := div_pos hK_pos hp_pos
    have hmul : (K : ℂ) ^ (1 - z) =
        (p : ℂ) ^ (1 - z) * (((K : ℝ) / (p : ℝ) : ℝ) : ℂ) ^ (1 - z) := by
      have hk_eq : (K : ℝ) = (p : ℝ) * ((K : ℝ) / (p : ℝ)) :=
        (mul_div_cancel₀ (K : ℝ) hp_pos.ne').symm
      calc (K : ℂ) ^ (1 - z) = (((K : ℝ) : ℂ)) ^ (1 - z) := by norm_cast
        _ = ((((p : ℝ) * ((K : ℝ) / (p : ℝ)) : ℝ) : ℂ)) ^ (1 - z) := by rw [← hk_eq]
        _ = ((p : ℝ) : ℂ) ^ (1 - z) * (((K : ℝ) / (p : ℝ) : ℝ) : ℂ) ^ (1 - z) := by
            rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp_pos.le hdiv_pos.le]
        _ = (p : ℂ) ^ (1 - z) * (((K : ℝ) / (p : ℝ) : ℝ) : ℂ) ^ (1 - z) := by norm_cast
    rw [hmul, ← mul_assoc, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp_ne0]
    have hexp1 : (-1 : ℂ) + (1 - z) = -z := by ring
    rw [hexp1]
  have hb3 : ‖(p : ℂ) ^ (-z) * (((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z)) -
        ((p : ℂ)⁻¹) * ((K : ℂ) ^ (1 - z) / (1 - z))‖ ≤
      (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) := by
    have hrew : (p : ℂ) ^ (-z) * (((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z)) -
        ((p : ℂ)⁻¹) * ((K : ℂ) ^ (1 - z) / (1 - z)) =
        -(p : ℂ) ^ (-z) *
          (((((K : ℝ) / (p : ℝ) : ℝ) : ℂ) ^ (1 - z) -
            (((K / p : ℕ) : ℝ) : ℂ) ^ (1 - z)) / (1 - z)) := by
      rw [← mul_div_assoc ((p : ℂ)⁻¹), ← hKp_scale, Complex.ofReal_natCast]
      ring
    have hab : ((K / p : ℕ) : ℝ) ≤ (K : ℝ) / (p : ℝ) :=
      (le_div_iff₀ hp_pos).mpr (by exact_mod_cast Nat.div_mul_le_self K p)
    have hsub_le1 : (K : ℝ) / (p : ℝ) - ((K / p : ℕ) : ℝ) ≤ 1 := by
      have hdiv := Nat.div_add_mod K p
      have hmod : K % p < p := Nat.mod_lt K hp1
      have hlt : K ≤ (K / p + 1) * p := by rw [add_mul, one_mul, mul_comm]; omega
      have hle_r : (K : ℝ) ≤ (((K / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      linarith [(div_le_iff₀ hp_pos).mpr hle_r]
    rw [hrew, norm_mul, norm_neg, hp_norm]
    have hmvt := norm_cpow_one_sub_div_sub_le hq_pos hab hz0 hz1
    calc (p : ℝ) ^ (-z.re) *
          ‖((((K : ℝ) / (p : ℝ) : ℝ) : ℂ) ^ (1 - z) -
              (((K / p : ℕ) : ℝ) : ℂ) ^ (1 - z)) / (1 - z)‖
        ≤ (p : ℝ) ^ (-z.re) *
            (((K : ℝ) / (p : ℝ) - ((K / p : ℕ) : ℝ)) * ((K / p : ℕ) : ℝ) ^ (-z.re)) :=
          mul_le_mul_of_nonneg_left hmvt (Real.rpow_nonneg hp_pos.le _)
      _ ≤ (p : ℝ) ^ (-z.re) * (1 * ((K / p : ℕ) : ℝ) ^ (-z.re)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsub_le1 (Real.rpow_nonneg hq_pos.le _))
            (Real.rpow_nonneg hp_pos.le _)
      _ ≤ (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) := by rw [one_mul]; exact hq_rpow
  have hp_sub : (((p - 1 : ℕ) : ℂ) / (p : ℂ)) = 1 - (p : ℂ)⁻¹ := by
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_div, div_self hp_ne0, one_div]
  have halg : charPartialSum (1 : DirichletCharacter ℂ p) z K -
        ((1 - (p : ℂ) ^ (-z)) * riemannZeta z +
          (((p - 1 : ℕ) : ℂ) / (p : ℂ)) * ((K : ℂ) ^ (1 - z) / (1 - z))) =
      (_root_.RHTower.dirichletPoly K z - (riemannZeta z + (K : ℂ) ^ (1 - z) / (1 - z))) -
      (p : ℂ) ^ (-z) *
        (_root_.RHTower.dirichletPoly (K / p) z -
          (riemannZeta z + ((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z))) -
      ((p : ℂ) ^ (-z) * (((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z)) -
        ((p : ℂ)⁻¹) * ((K : ℂ) ^ (1 - z) / (1 - z))) := by
    rw [charPartialSum_principal_prime_eq hp z K, hp_sub]
    ring
  rw [halg]
  have ht1 := norm_sub_le
    ((_root_.RHTower.dirichletPoly K z - (riemannZeta z + (K : ℂ) ^ (1 - z) / (1 - z))) -
      (p : ℂ) ^ (-z) *
        (_root_.RHTower.dirichletPoly (K / p) z -
          (riemannZeta z + ((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z))))
    ((p : ℂ) ^ (-z) * (((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z)) -
      ((p : ℂ)⁻¹) * ((K : ℂ) ^ (1 - z) / (1 - z)))
  have ht2 := norm_sub_le
    (_root_.RHTower.dirichletPoly K z - (riemannZeta z + (K : ℂ) ^ (1 - z) / (1 - z)))
    ((p : ℂ) ^ (-z) *
      (_root_.RHTower.dirichletPoly (K / p) z -
        (riemannZeta z + ((K / p : ℕ) : ℂ) ^ (1 - z) / (1 - z))))
  have hrhs : (‖z‖ / z.re) * (K : ℝ) ^ (-z.re) +
      (‖z‖ / z.re) * (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) +
      (2 : ℝ) ^ z.re * (K : ℝ) ^ (-z.re) =
      principalEMConstant z * (K : ℝ) ^ (-z.re) := by
    unfold principalEMConstant; ring
  linarith only [ht1, ht2, hb1, hb2, hb3, hrhs]

private lemma iterate_strideMean_affine {q : ℕ} (hq : 1 ≤ q) (M : ℕ)
    (c α : ℂ) (H : ℕ → ℂ) :
    (strideMean q 1)^[M] (fun K : ℕ => c + α * H K) =
      fun N : ℕ => c + α * (strideMean q 1)^[M] H N := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, strideMean_add,
      strideMean_const hq 1 c, strideMean_smul]
    rfl

private lemma norm_iterate_strideMean_sub_le_of_ge {q : ℕ} (hq : 1 ≤ q) (M N : ℕ)
    (F G : ℕ → ℂ) {E : ℝ} (_ : 0 ≤ E) (hpt : ∀ K : ℕ, N ≤ K → ‖F K - G K‖ ≤ E) :
    ‖(strideMean q 1)^[M] F N - (strideMean q 1)^[M] G N‖ ≤ E := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  induction M generalizing N with
  | zero =>
    simpa only [Function.iterate_zero_apply] using hpt N le_rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      strideMean_apply, strideMean_apply, ← mul_sub, ← Finset.sum_sub_distrib,
      norm_mul, norm_inv, Complex.norm_natCast]
    calc (q : ℝ)⁻¹ * ‖∑ r ∈ Finset.range q,
            ((strideMean q 1)^[M] F (N + r * 1) - (strideMean q 1)^[M] G (N + r * 1))‖
        ≤ (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q,
            ‖(strideMean q 1)^[M] F (N + r * 1) - (strideMean q 1)^[M] G (N + r * 1)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hq_pos.le)
      _ ≤ (q : ℝ)⁻¹ * ∑ _r ∈ Finset.range q, E :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ =>
              ih (N + r * 1) fun K hK => hpt K ((Nat.le_add_right N _).trans hK))
            (inv_nonneg.mpr hq_pos.le)
      _ = E := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- **Exact prime-modulus principal periodic-Euler pole-drift theorem:**
for every prime `p`, every `N ≥ p`, every order `M : ℕ`, and every `z` with `0 < Re z` and `z ≠ 1`,
`periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M z` equals `(1 - p^{-z}) ζ(z)` plus the
un-annihilated zero-frequency pole drift `((p - 1) / p) (strideMean p 1)^[M] (K ↦ K^{1 - z} / (1 - z)) N`
within `principalEMConstant z * N^{-Re z}`. -/
theorem norm_periodicEulerPartialSum_principal_prime_sub_zeta_add_pole_le
    {p : ℕ} (hp : p.Prime) {N : ℕ} (hpN : p ≤ N) (M : ℕ)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    ‖periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M z -
        ((1 - (p : ℂ) ^ (-z)) * riemannZeta z +
          (((p - 1 : ℕ) : ℂ) / (p : ℂ)) *
            (strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - z) / (1 - z)) N)‖ ≤
      principalEMConstant z * (N : ℝ) ^ (-z.re) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hp1.trans hpN)
  have hC_pos : 0 < principalEMConstant z := principalEMConstant_pos hz0
  unfold periodicEulerPartialSum
  have haff := congrFun
    (iterate_strideMean_affine hp1 M ((1 - (p : ℂ) ^ (-z)) * riemannZeta z)
      (((p - 1 : ℕ) : ℂ) / (p : ℂ)) (fun K : ℕ => (K : ℂ) ^ (1 - z) / (1 - z))) N
  rw [← haff]
  refine norm_iterate_strideMean_sub_le_of_ge hp1 M N _ _ (by positivity) fun K hNK => ?_
  exact (norm_charPartialSum_principal_prime_sub_zeta_add_pole_le hp (hpN.trans hNK) hz0 hz1).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hN_pos (Nat.cast_le.mpr hNK) (by linarith)) hC_pos.le)

/-! ### Part 3: Zero-Blind Pole-Drift Divergence and Pole-Subtracted Defect Collapse at `ζ(w) = 0` -/

/-- Pole-subtracted principal periodic-Euler partial sum at prime modulus `p`, removing the
un-cancelled zero-frequency archimedean pole drift of `(strideMean p 1)^[M]`. -/
def poleSubtractedPrincipalEulerSum (p N M : ℕ) (z : ℂ) : ℂ :=
  periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M z -
    (((p - 1 : ℕ) : ℂ) / (p : ℂ)) *
      (strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - z) / (1 - z)) N

theorem norm_poleSubtractedPrincipalEulerSum_sub_LFunction_le
    {p : ℕ} (hp : p.Prime) {N : ℕ} (hpN : p ≤ N) (M : ℕ)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    ‖poleSubtractedPrincipalEulerSum p N M z -
        (1 - (p : ℂ) ^ (-z)) * riemannZeta z‖ ≤
      principalEMConstant z * (N : ℝ) ^ (-z.re) := by
  unfold poleSubtractedPrincipalEulerSum
  have h := norm_periodicEulerPartialSum_principal_prime_sub_zeta_add_pole_le hp hpN M hz0 hz1
  rwa [sub_add_eq_sub_sub, sub_right_comm] at h

private lemma norm_iterate_strideMean_window_sub_const_le
    {q : ℕ} (hq : 1 ≤ q) (M N : ℕ) (H : ℕ → ℂ) (c : ℂ) {E : ℝ} (_ : 0 ≤ E)
    (hwin : ∀ K : ℕ, N ≤ K → K ≤ N + M * (q - 1) → ‖H K - c‖ ≤ E) :
    ‖(strideMean q 1)^[M] H N - c‖ ≤ E := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  induction M generalizing N with
  | zero =>
    simpa only [Function.iterate_zero_apply] using hwin N le_rfl (by simp)
  | succ M ih =>
    have hconst : c = (q : ℂ)⁻¹ * ∑ _r ∈ Finset.range q, c := by
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hq0, one_mul]
    rw [Function.iterate_succ_apply', strideMean_apply, hconst, ← mul_sub,
      ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    calc (q : ℝ)⁻¹ * ‖∑ r ∈ Finset.range q, ((strideMean q 1)^[M] H (N + r * 1) - c)‖
        ≤ (q : ℝ)⁻¹ * ∑ r ∈ Finset.range q, ‖(strideMean q 1)^[M] H (N + r * 1) - c‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hq_pos.le)
      _ ≤ (q : ℝ)⁻¹ * ∑ _r ∈ Finset.range q, E := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_)
            (inv_nonneg.mpr hq_pos.le)
          have hr_lt : r < q := Finset.mem_range.mp hr
          refine ih (N + r * 1) fun K hK1 hK2 => hwin K
            ((Nat.le_add_right N _).trans hK1) ?_
          rw [Nat.succ_mul]
          omega
      _ = E := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- **Zero-blind pole-drift divergence of un-subtracted `periodicEulerPartialSum 1_p` at strip zeros:**
for every `w` with `0 < Re w < 1` (specifically when `ζ(w) = 0`, where `(1 - p^{-w}) ζ(w) = 0`),
at linear cutoff `N(p) = max 2 ⌈4 ‖1 - w‖⌉₊ · p M + p - 1` (`M = vaughanDispersionOrder p (1 - conj w)`),
there exists `P₀` such that for every prime `p ≥ P₀`, `‖periodicEulerPartialSum 1_p N(p) M w‖`
exceeds `(1 / (4 ‖1 - w‖)) (p : ℝ)^{1 - Re w}` and strictly beats `periodicEulerTailBound p N(p) M w`
despite `(1 - p^{-w}) ζ(w) = 0`. -/
theorem norm_periodicEulerPartialSum_principal_prime_diverges_even_at_zero
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1) (hζ : riemannZeta w = 0) :
    let κ : ℕ := max 2 (Nat.ceil (4 * ‖1 - w‖))
    ∃ P₀ : ℕ, ∀ {p : ℕ}, p.Prime → P₀ ≤ p →
      let M : ℕ := vaughanDispersionOrder p (1 - conj w)
      let N : ℕ := κ * p * M + p - 1
      (1 / (4 * ‖1 - w‖)) * (p : ℝ) ^ (1 - w.re) <
        ‖periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M w‖ ∧
      periodicEulerTailBound p N M w <
        ‖periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M w‖ := by
  dsimp only
  have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne1.symm)
  set κ : ℕ := max 2 (Nat.ceil (4 * ‖1 - w‖))
  have hκ2 : 2 ≤ κ := le_max_left _ _
  have hκ_ge : 4 * ‖1 - w‖ ≤ (κ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  set P₀ : ℕ := max 2 (Nat.ceil (((8 * ‖1 - w‖ * (principalEMConstant w + 1)) + 1) ^
    (1 / (1 - w.re)))) + 1
  refine ⟨P₀, fun {p} hp hpP => ?_⟩
  set M : ℕ := vaughanDispersionOrder p (1 - conj w)
  set N : ℕ := κ * p * M + p - 1
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.one_lt.le
  have hM10 : 10 ≤ M := by dsimp only [M, vaughanDispersionOrder]; omega
  have hM1 : 1 ≤ M := by omega
  have h2pM_le_N : 2 * p * M + p - 1 ≤ N := by
    dsimp only [N]
    exact Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right M (Nat.mul_le_mul_right p hκ2)) p) 1
  have hpN : p ≤ N := by
    have h1 : p ≤ 2 * p * M + p - 1 := by
      have : 2 ≤ 2 * p * M := by nlinarith only [hp2, hM1]
      omega
    exact h1.trans h2pM_le_N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hp.pos.trans_le hpN)
  have hκpM_le_N : (κ : ℝ) * (p : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
    have hnat : κ * p * M ≤ N := by
      dsimp only [N]; omega
    exact_mod_cast hnat
  have hpole_win : ∀ K : ℕ, N ≤ K → K ≤ N + M * (p - 1) →
      ‖(K : ℂ) ^ (1 - w) / (1 - w) - (N : ℂ) ^ (1 - w) / (1 - w)‖ ≤
        (1 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) := by
    intro K hNK hK_hi
    have hsub_div : (K : ℂ) ^ (1 - w) / (1 - w) - (N : ℂ) ^ (1 - w) / (1 - w) =
        (((K : ℝ) : ℂ) ^ (1 - w) - ((N : ℝ) : ℂ) ^ (1 - w)) / (1 - w) := by
      norm_cast; ring
    rw [hsub_div]
    have hmvt := norm_cpow_one_sub_div_sub_le hN_pos (Nat.cast_le.mpr hNK) hw0 hw_ne1
    have hdiff_le : (K : ℝ) - (N : ℝ) ≤ (M : ℝ) * (p : ℝ) := by
      have h1 : K - N ≤ M * p := by
        have h2 : M * (p - 1) ≤ M * p := Nat.mul_le_mul_left M (Nat.sub_le p 1)
        omega
      have h3 : (((K - N : ℕ) : ℝ)) ≤ ((M * p : ℕ) : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_sub hNK, Nat.cast_mul] at h3
      exact h3
    have hMp_le : (M : ℝ) * (p : ℝ) ≤ (1 / (4 * ‖1 - w‖)) * (N : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      calc (M : ℝ) * (p : ℝ) * (4 * ‖1 - w‖)
          = 4 * ‖1 - w‖ * ((M : ℝ) * (p : ℝ)) := by ring
        _ ≤ (κ : ℝ) * ((M : ℝ) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hκ_ge (by positivity)
        _ = (κ : ℝ) * (p : ℝ) * (M : ℝ) := by ring
        _ ≤ (N : ℝ) := hκpM_le_N
    calc ‖(((K : ℝ) : ℂ) ^ (1 - w) - ((N : ℝ) : ℂ) ^ (1 - w)) / (1 - w)‖
        ≤ ((K : ℝ) - (N : ℝ)) * (N : ℝ) ^ (-w.re) := hmvt
      _ ≤ ((1 / (4 * ‖1 - w‖)) * (N : ℝ)) * (N : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (hdiff_le.trans hMp_le) (Real.rpow_nonneg hN_pos.le _)
      _ = (1 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) := by
          rw [mul_assoc]
          congr 1
          nth_rw 1 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos, ← sub_eq_add_neg]
  have hmean_close := norm_iterate_strideMean_window_sub_const_le hp.one_lt.le M N
    (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) ((N : ℂ) ^ (1 - w) / (1 - w))
    (by positivity) hpole_win
  have hNpole_norm : ‖(N : ℂ) ^ (1 - w) / (1 - w)‖ =
      (1 / ‖1 - w‖) * (N : ℝ) ^ (1 - w.re) := by
    rw [norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.sub_re, Complex.one_re,
      div_eq_inv_mul, one_div]
  have hmean_ge : (3 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) ≤
      ‖(strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) N‖ := by
    have htri := norm_sub_norm_le
      ((N : ℂ) ^ (1 - w) / (1 - w))
      ((strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) N)
    rw [norm_sub_rev, hNpole_norm] at htri
    have hcoef : (1 / ‖1 - w‖) * (N : ℝ) ^ (1 - w.re) -
        (1 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) =
        (3 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) := by
      field_simp [h1w_pos.ne']; ring
    linarith only [htri, hmean_close, hcoef]
  have hp_ratio_ge : (1 / 2 : ℝ) ≤ ‖(((p - 1 : ℕ) : ℂ) / (p : ℂ))‖ := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one, div_le_div_iff₀ two_pos hp_pos]
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith only [hp2r]
  have hem := norm_periodicEulerPartialSum_principal_prime_sub_zeta_add_pole_le
    hp hpN M hw0 hw_ne1
  rw [hζ, mul_zero, zero_add] at hem
  have htri_em := norm_sub_norm_le
    ((((p - 1 : ℕ) : ℂ) / (p : ℂ)) *
      (strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) N)
    (periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M w)
  rw [norm_sub_rev, norm_mul] at htri_em
  have hprod_ge : (3 / (8 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) ≤
      ‖(((p - 1 : ℕ) : ℂ) / (p : ℂ))‖ *
        ‖(strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) N‖ := by
    calc (3 / (8 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re)
        = (1 / 2 : ℝ) * ((3 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re)) := by ring
      _ ≤ ‖(((p - 1 : ℕ) : ℂ) / (p : ℂ))‖ *
            ‖(strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) N‖ :=
          mul_le_mul hp_ratio_ge hmean_ge (by positivity) (norm_nonneg _)
  have hp_big : 8 * ‖1 - w‖ * (principalEMConstant w + 1) < (p : ℝ) ^ (1 - w.re) := by
    set B_thr : ℝ := 8 * ‖1 - w‖ * (principalEMConstant w + 1) + 1
    have hB_pos : 0 < B_thr := by
      dsimp only [B_thr]; have := principalEMConstant_pos hw0; positivity
    have hp_gt : B_thr ^ (1 / (1 - w.re)) < (p : ℝ) := by
      have h1 : Nat.ceil (B_thr ^ (1 / (1 - w.re))) < p := by
        have hle_max : Nat.ceil (B_thr ^ (1 / (1 - w.re))) ≤
            max 2 (Nat.ceil (B_thr ^ (1 / (1 - w.re)))) := le_max_right _ _
        have hP_eq : max 2 (Nat.ceil (B_thr ^ (1 / (1 - w.re)))) + 1 = P₀ := rfl
        omega
      exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr h1)
    have hpow := Real.rpow_lt_rpow (by positivity) hp_gt (by linarith : 0 < 1 - w.re)
    rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel (by linarith : 1 - w.re ≠ 0),
      Real.rpow_one] at hpow
    dsimp only [B_thr] at hpow
    linarith only [hpow]
  have herr_small : principalEMConstant w * (N : ℝ) ^ (-w.re) <
      (1 / (8 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := hp_ge1.trans (Nat.cast_le.mpr hpN)
    have hp_le_N_pow : (p : ℝ) ^ (1 - w.re) ≤ (N : ℝ) ^ (1 - w.re) :=
      Real.rpow_le_rpow hp_pos.le (Nat.cast_le.mpr hpN) (by linarith)
    have hN_neg : (N : ℝ) ^ (-w.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    calc principalEMConstant w * (N : ℝ) ^ (-w.re)
        ≤ (principalEMConstant w + 1) * 1 :=
          mul_le_mul (by linarith) hN_neg (by positivity)
            (by have := principalEMConstant_pos hw0; positivity)
      _ < (1 / (8 * ‖1 - w‖)) * (p : ℝ) ^ (1 - w.re) := by
          rw [mul_one, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
          linarith only [hp_big]
      _ ≤ (1 / (8 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) :=
          mul_le_mul_of_nonneg_left hp_le_N_pow (by positivity)
  have hmain_gt : (1 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) <
      ‖periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M w‖ := by
    have hsub_coef : (3 / (8 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) -
        (1 / (8 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) =
        (1 / (4 * ‖1 - w‖)) * (N : ℝ) ^ (1 - w.re) := by
      field_simp [h1w_pos.ne']; ring
    linarith only [htri_em, hem, hprod_ge, herr_small, hsub_coef]
  have hp_pow_le : (p : ℝ) ^ (1 - w.re) ≤ (N : ℝ) ^ (1 - w.re) :=
    Real.rpow_le_rpow hp_pos.le (Nat.cast_le.mpr hpN) (by linarith)
  have hgt_p : (1 / (4 * ‖1 - w‖)) * (p : ℝ) ^ (1 - w.re) <
      ‖periodicEulerPartialSum (1 : DirichletCharacter ℂ p) N M w‖ :=
    (mul_le_mul_of_nonneg_left hp_pow_le (by positivity)).trans_lt hmain_gt
  refine ⟨hgt_p, ?_⟩
  -- Compare against `periodicEulerTailBound p N M w`:
  have hanti : periodicEulerTailBound p N M w ≤
      periodicEulerTailBound p (2 * p * M + p - 1) M w := by
    unfold periodicEulerTailBound
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos
      (by positivity : 0 < ((2 * p * M + p - 1 : ℕ) : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right h2pM_le_N 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have him_M : |w.im| ≤ (M : ℝ) := by
    have him_eq : |(1 - conj w).im| = |w.im| := by
      simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
    have hceil_le : ⌈|(1 - conj w).im|⌉₊ ≤ M := by
      dsimp only [M, vaughanDispersionOrder]; omega
    rw [him_eq] at hceil_le
    exact (Nat.le_ceil |w.im|).trans (Nat.cast_le.mpr hceil_le)
  have hlin := (periodicEulerTailBound_linear_le hp2 hM1 hw0 hw1.le him_M).2 hM10
  set s_refl : ℂ := 1 - conj w
  have hs_re : s_refl.re = 1 - w.re := by
    simp only [s_refl, Complex.sub_re, Complex.one_re, Complex.conj_re]
  have hs0 : 0 < s_refl.re := by rw [hs_re]; linarith
  have hM_half : 5 * (Nat.log 2 p + 1) + ⌈4 / s_refl.re⌉₊ ≤ M / 2 := by
    refine (Nat.le_div_iff_mul_le zero_lt_two).mpr ?_
    dsimp only [M, s_refl, vaughanDispersionOrder]; omega
  have h2_pow_p : (p : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (5 * (Nat.log 2 p + 1)) := by
    have hlt_nat : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self one_lt_two p
    have hlt_r : (p : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 p + 1) := by exact_mod_cast hlt_nat.le
    calc (p : ℝ) ^ (4 : ℕ) ≤ (p : ℝ) ^ (5 : ℕ) := pow_le_pow_right₀ hp_ge1 (by decide)
      _ ≤ ((2 : ℝ) ^ (Nat.log 2 p + 1)) ^ (5 : ℕ) := pow_le_pow_left₀ hp_pos.le hlt_r 5
      _ = (2 : ℝ) ^ (5 * (Nat.log 2 p + 1)) := by rw [← pow_mul, mul_comm]
  have h2_pow_s : 4 / s_refl.re < (2 : ℝ) ^ ⌈4 / s_refl.re⌉₊ := by
    have h1 : 4 / s_refl.re ≤ (⌈4 / s_refl.re⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / s_refl.re⌉₊ : ℝ) < (2 : ℝ) ^ ⌈4 / s_refl.re⌉₊ := by
      exact_mod_cast Nat.lt_two_pow_self (n := ⌈4 / s_refl.re⌉₊)
    linarith
  have htail_lt_inv : (p : ℝ) ^ 3 / (2 : ℝ) ^ (M / 2) < (s_refl.re / 4) * (p : ℝ)⁻¹ := by
    rw [div_lt_iff₀ (by positivity)]
    have hprod_lt : (p : ℝ) ^ (4 : ℕ) * (4 / s_refl.re) < (2 : ℝ) ^ (M / 2) := by
      calc (p : ℝ) ^ (4 : ℕ) * (4 / s_refl.re)
          < (2 : ℝ) ^ (5 * (Nat.log 2 p + 1)) * (2 : ℝ) ^ ⌈4 / s_refl.re⌉₊ :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h2_pow_p h2_pow_s
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (5 * (Nat.log 2 p + 1) + ⌈4 / s_refl.re⌉₊) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ (M / 2) := pow_le_pow_right₀ one_le_two hM_half
    calc (p : ℝ) ^ 3 = (s_refl.re / 4) * (p : ℝ)⁻¹ * ((p : ℝ) ^ (4 : ℕ) * (4 / s_refl.re)) := by
          field_simp [hp_pos.ne', hs0.ne']
      _ < (s_refl.re / 4) * (p : ℝ)⁻¹ * (2 : ℝ) ^ (M / 2) :=
          mul_lt_mul_of_pos_left hprod_lt (by positivity)
  have hinv_le' : (s_refl.re / 4) * (p : ℝ)⁻¹ ≤
      (1 / (4 * ‖1 - w‖)) * (p : ℝ) ^ (1 - w.re) := by
    have hle1 : (s_refl.re / 4) * (p : ℝ)⁻¹ ≤ 1 := by
      have h1 : s_refl.re / 4 ≤ 1 := by rw [hs_re]; linarith
      have h2 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_ge1
      exact mul_le_one₀ h1 (inv_nonneg.mpr hp_pos.le) h2
    have hge1 : 1 ≤ (1 / (4 * ‖1 - w‖)) * (p : ℝ) ^ (1 - w.re) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hC0 : 0 < principalEMConstant w := principalEMConstant_pos hw0
      have : 4 * ‖1 - w‖ * 1 ≤ 8 * ‖1 - w‖ * (principalEMConstant w + 1) := by nlinarith
      linarith only [this, hp_big]
    exact hle1.trans hge1
  exact (hanti.trans_lt (hlin.trans_lt (htail_lt_inv.trans_le hinv_le'))).trans hgt_p

/-- **Exact `O_w(p^{-1/2})` zero-locus collapse of the principal Vaughan–Euler defect:**
at any right-strip zero `ζ(w) = 0` (`1 / 2 ≤ Re w < 1`), for every prime `p`, every `N ≥ p`,
every `M : ℕ`, and `D = ⌊p^{(2 Re w - 1) / 2}⌋₊`, `vaughanEulerDefect (1 : DirichletCharacter ℂ p) D N M w`
collapses within `principalEMConstant w * p^{-1/2}` to
`1 - ((p - 1) / p) * moebiusCharPoly 1_p D w * (strideMean p 1)^[M] (K ↦ K^{1 - w} / (1 - w)) N`. -/
theorem norm_vaughanEulerDefect_principal_prime_sub_pole_term_le_at_zeta_zero
    {w : ℂ} (hlo : 1 / 2 ≤ w.re) (hhi : w.re < 1) (hζ : riemannZeta w = 0)
    {p : ℕ} (hp : p.Prime) {N : ℕ} (hpN : p ≤ N) (M : ℕ) :
    let D : ℕ := ⌊(p : ℝ) ^ ((2 * w.re - 1) / 2)⌋₊
    ‖vaughanEulerDefect (1 : DirichletCharacter ℂ p) D N M w -
        (1 - (((p - 1 : ℕ) : ℂ) / (p : ℂ)) *
          moebiusCharPoly (1 : DirichletCharacter ℂ p) D w *
            (strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) N)‖ ≤
      principalEMConstant w * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  set D : ℕ := ⌊(p : ℝ) ^ ((2 * w.re - 1) / 2)⌋₊
  have hw0 : 0 < w.re := by linarith
  have hw_ne1 : w ≠ 1 := fun h => hhi.ne (by rw [h, Complex.one_re])
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hid : vaughanEulerDefect (1 : DirichletCharacter ℂ p) D N M w -
        (1 - (((p - 1 : ℕ) : ℂ) / (p : ℂ)) *
          moebiusCharPoly (1 : DirichletCharacter ℂ p) D w *
            (strideMean p 1)^[M] (fun K : ℕ => (K : ℂ) ^ (1 - w) / (1 - w)) N) =
      -(moebiusCharPoly (1 : DirichletCharacter ℂ p) D w *
          poleSubtractedPrincipalEulerSum p N M w) := by
    unfold vaughanEulerDefect poleSubtractedPrincipalEulerSum
    ring
  rw [hid, norm_neg, norm_mul]
  have hM_le : ‖moebiusCharPoly (1 : DirichletCharacter ℂ p) D w‖ ≤
      (p : ℝ) ^ (w.re - 1 / 2) := by
    unfold moebiusCharPoly
    have hsum : ‖∑ d ∈ Finset.Icc 1 D,
          (ArithmeticFunction.moebius d : ℂ) * (1 : DirichletCharacter ℂ p) d *
            (d : ℂ) ^ (-w)‖ ≤ (D : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 D,
              ‖(ArithmeticFunction.moebius d : ℂ) * (1 : DirichletCharacter ℂ p) d *
                (d : ℂ) ^ (-w)‖)
          ≤ ∑ _d ∈ Finset.Icc 1 D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
            have hdr1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
            rw [norm_mul, norm_mul, show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
              Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
            have hm1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
              rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have hc1 : ‖(1 : DirichletCharacter ℂ p) d‖ ≤ 1 :=
              (1 : DirichletCharacter ℂ p).norm_le_one _
            have hr1 : (d : ℝ) ^ (-w.re) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith)
            exact mul_le_one₀ (mul_le_one₀ hm1 (norm_nonneg _) hc1)
              (Real.rpow_nonneg hd_pos.le _) hr1
        _ = (D : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    have hD_le : (D : ℝ) ≤ (p : ℝ) ^ (w.re - 1 / 2) := by
      have h1 : (D : ℝ) ≤ (p : ℝ) ^ ((2 * w.re - 1) / 2) := Nat.floor_le (by positivity)
      rwa [show (2 * w.re - 1) / 2 = w.re - 1 / 2 by ring] at h1
    exact hsum.trans hD_le
  have hpole_le : ‖poleSubtractedPrincipalEulerSum p N M w‖ ≤
      principalEMConstant w * (p : ℝ) ^ (-w.re) := by
    have h0 := norm_poleSubtractedPrincipalEulerSum_sub_LFunction_le hp hpN M hw0 hw_ne1
    rw [hζ, mul_zero, sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp_pos (Nat.cast_le.mpr hpN) (by linarith))
      (principalEMConstant_pos hw0).le)
  calc ‖moebiusCharPoly (1 : DirichletCharacter ℂ p) D w‖ *
          ‖poleSubtractedPrincipalEulerSum p N M w‖
      ≤ (p : ℝ) ^ (w.re - 1 / 2) * (principalEMConstant w * (p : ℝ) ^ (-w.re)) :=
        mul_le_mul hM_le hpole_le (norm_nonneg _) (by positivity)
    _ = principalEMConstant w * ((p : ℝ) ^ (w.re - 1 / 2) * (p : ℝ) ^ (-w.re)) := by ring
    _ = principalEMConstant w * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hp_pos]
        congr 2; ring

#print axioms sum_normSq_all_vaughanEulerDefect_and_uncentered_progression_le_rpow
#print axioms norm_residueProgressionDefect_and_mean_le_rpow
#print axioms charPartialSum_principal_prime_eq
#print axioms norm_charPartialSum_principal_prime_sub_zeta_add_pole_le
#print axioms norm_periodicEulerPartialSum_principal_prime_sub_zeta_add_pole_le
#print axioms norm_periodicEulerPartialSum_principal_prime_diverges_even_at_zero
#print axioms norm_vaughanEulerDefect_principal_prime_sub_pole_term_le_at_zeta_zero

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
