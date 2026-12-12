import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage2HighTransportAndZeroFree
import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingMajorArcEngine

/-!
# Unconditional power-saving Prime Number Theorem and signed polynomial major arcs

Discharging `PowerSavingMajorArcEngine` against the unconditional zero-free half-plane
`Re s > 139987 / 160000` (`Stage2HighTransportAndZeroFree`) establishes unconditionally:

* `abs_chebyshevPsi_sub_le_stage2` and `abs_chebyshevTheta_sub_le_stage2`:
  `|ψ(x) - x| ≤ 800 (A + 2) x^(139987/160000) (log x)^2` and
  `|θ(x) - x| ≤ 802 (A + 2) x^(139987/160000) (log x)^2` for all `x ≥ 2^32`.
* `exists_norm_sum_twistedVM_le_power_saving`: single universal `N₀` (independent of `M`) giving
  `‖∑_{N < n ≤ t} χ(n) Λ(n)‖ ≤ (7 + log M) N^(49/50)` for all `M ≥ 1`, primitive `χ ≠ 1 (mod M)`,
  and `N ≤ t ≤ 2N`.
* `exists_norm_sum_primeLog_majorArc_sub_le`: phase-preserving polynomial-modulus major-arc
  asymptotic for all coprime `(a, q)` with `1 ≤ q < N` and `N ≤ Q ≤ 2N`, with no Siegel-zero
  exception.
-/

namespace GaloisForLFunctions.Goldbach.MajorArcs

open Finset ArithmeticFunction
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.ShortIntervalPrimesInProgressions
open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-- Every zero copy of `ξ` lies in the strip `[20013 / 160000, 139987 / 160000]`. -/
theorem xiZeroCopy_re_mem_stage2_strip (q : RHTower.XiZeroCopy) :
    ((q.1 : ℂ)).re ∈ Set.Icc (20013 / 160000 : ℝ) (139987 / 160000 : ℝ) :=
  _root_.GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_zero_mem_stage2_vertex_strip
    (RHTower.xiZeroCopy_re_pos q)
    ((RHTower.xi_eq_zero_iff (RHTower.xiZeroCopy_re_pos q) (RHTower.xiZeroCopy_ne_one q)).mp
      (RHTower.xi_xiZeroCopy_eq_zero q))

theorem xiZeroCopy_re_le_stage2 (q : RHTower.XiZeroCopy) :
    ((q.1 : ℂ)).re ≤ stage2Exponent :=
  (xiZeroCopy_re_mem_stage2_strip q).2

/-- Every zero of a primitive nonprincipal Dirichlet `L`-function satisfies
`Re ρ ≤ 139987 / 160000`. -/
theorem LZero_re_le_stage2 (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M)
    (hχ : χ ≠ 1) (hprim : χ.IsPrimitive) (q : LZero χ) :
    q.point.re ≤ 139987 / 160000 :=
  le_of_not_gt fun hgt =>
    _root_.GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.DirichletCharacter.LFunction_ne_zero_of_stage2_vertex_lt_re
      χ hgt (fun h => hχ h.1) (LFunction_point_eq_zero hχ hprim q)

/-- **Unconditional Von Koch Prime Number Theorem (`ψ`) at exponent `139987 / 160000 < 7 / 8`.** -/
theorem abs_chebyshevPsi_sub_le_stage2 {x : ℝ} (hx : (4294967296 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤
      800 * (RHTower.xiLineTwoLogDerivConstant + 2) * x ^ stage2Exponent * Real.log x ^ 2 :=
  abs_chebyshevPsi_sub_le_of_re_le xiZeroCopy_re_le_stage2 hx

/-- **Unconditional Von Koch Prime Number Theorem (`θ`) at exponent `139987 / 160000 < 7 / 8`.** -/
theorem abs_chebyshevTheta_sub_le_stage2 {x : ℝ} (hx : (4294967296 : ℝ) ≤ x) :
    |Chebyshev.theta x - x| ≤
      802 * (RHTower.xiLineTwoLogDerivConstant + 2) * x ^ stage2Exponent * Real.log x ^ 2 :=
  abs_chebyshevTheta_sub_le_of_re_le xiZeroCopy_re_le_stage2 hx

/-- **Modulus-uniform power-saving twisted Chebyshev bound**, unconditionally across all moduli. -/
theorem exists_norm_sum_twistedVM_le_power_saving :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ ≠ 1 →
      χ.IsPrimitive → ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
        ‖∑ n ∈ Ioc N t, twistedVM χ n‖ ≤ (7 + Real.log M) * (N : ℝ) ^ (49 / 50 : ℝ) :=
  exists_norm_sum_twistedVM_le_of_re_le LZero_re_le_stage2

/-- **Phase-preserving polynomial-modulus major-arc theorem for log-weighted primes**,
unconditionally for all coprime `(a, q)` with `1 ≤ q < N` and `N ≤ Q ≤ 2N`. -/
theorem exists_norm_sum_primeLog_majorArc_sub_le :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N →
      ∀ θ : ℝ, ∀ Q : ℕ, N ≤ Q → Q ≤ 2 * N →
        ‖∑ p ∈ (Ioc N Q).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)‖ ≤
          (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * |θ| * N) :=
  exists_norm_sum_primeLog_majorArc_sub_le_of_re_le xiZeroCopy_re_le_stage2 LZero_re_le_stage2

end

end GaloisForLFunctions.Goldbach.MajorArcs

#print axioms GaloisForLFunctions.Goldbach.MajorArcs.xiZeroCopy_re_mem_stage2_strip
#print axioms GaloisForLFunctions.Goldbach.MajorArcs.LZero_re_le_stage2
#print axioms GaloisForLFunctions.Goldbach.MajorArcs.abs_chebyshevPsi_sub_le_stage2
#print axioms GaloisForLFunctions.Goldbach.MajorArcs.abs_chebyshevTheta_sub_le_stage2
#print axioms GaloisForLFunctions.Goldbach.MajorArcs.exists_norm_sum_twistedVM_le_power_saving
#print axioms GaloisForLFunctions.Goldbach.MajorArcs.phaseCoeff_one_eq_moebius
#print axioms GaloisForLFunctions.Goldbach.MajorArcs.norm_sum_addPhase_sub_moebius_le
#print axioms GaloisForLFunctions.Goldbach.MajorArcs.exists_norm_sum_primeLog_majorArc_sub_le
