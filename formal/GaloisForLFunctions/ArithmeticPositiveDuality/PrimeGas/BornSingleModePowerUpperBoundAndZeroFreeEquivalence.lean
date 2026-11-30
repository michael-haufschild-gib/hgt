import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBornScaledDeficitObstructionAndPowerLaw
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage1TrueVertexHighTransportAndZeroFree
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage2HighTransportAndZeroFree
import GaloisForLFunctions.HTGeometry.RealAnalyticZeroFiniteness
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Unconditional Single-Mode Born Power Upper Bound on `(0, 20013 / 160000)`, `σ ≥ 1 / 3` Unshifted Divergence Obstruction, and Universal Critical-Exponent Equivalence

For `0 < σ < 1 / 2`, `t ∈ ℝ`, and `k ∈ ℤ`, `zeta_zero_forces_direct_bornCoefficient_sub_smooth_power_excess`
shows that any left-hand zero `ρ` of `riemannZeta` (`0 < Re ρ < 1 / 2`, `riemannZeta ρ = 0`) forces an
unbounded power-scaled fluctuation `(N + 2)^α · ‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖`
for every `k₀ ≠ 0` and every `α ∈ (Re ρ, 1 / 2)`. This module establishes the matching unconditional
upper-bound theory, the sharp `σ = 1 / 3` lower-endpoint obstruction for unshifted `smoothBornCoefficient`,
the exact constant-renormalized equivalence across the entire strip `0 < σ < 1 / 2`, and the Stage-2
sub-Farkas-barrier extension to `(0, 20013 / 160000)`:

1. **Global Stage-1 and Stage-2 sub-Farkas-barrier zero-abscissa bounds
   (`zeroReSup_le_stage1_vertex`, `zeroReSup_le_stage2_vertex`, `zeroReSup_lt_stage1_farkas_barrier`):**
   Unconditionally, `_root_.RHTower.zeroReSup ≤ 139987 / 160000 < 14925581 / 17059187 < 139989 / 160000`
   (`1 - zeroReSup ≥ 20013 / 160000 > 2133606 / 17059187 > 20011 / 160000 > 2401 / 19200 > 3001 / 24000`).

2. **Direct unconditional matching power upper bound without reconstructing `θ(x)` from the mode
   (`bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min`,
   `unshifted_bornCoefficient_power_tendsto_zero_below_one_third`,
   `unconditional_stage2_matching_bornCoefficient_power_upper_bound`,
   `unconditional_stage2_left_zero_exclusion_via_matching_mode_power_bound`):**
   - Directly from complex Abel summation (`primeCpowSumIoc_sub_main`) and `exists_abs_chebyshevPsi_sub_le_rpow`,
     for every `0 < σ < 1 / 2`, `t ∈ ℝ`, `k ∈ ℤ`, and `α < min(1 - zeroReSup, 1 - 2σ)`,
     `(N + 2)^α · ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖ → 0` as `N → ∞`.
   - Unconditionally, for every `ρ ∈ ℂ` with `0 < Re ρ < 20013 / 160000` and every `k₀ ∈ ℤ`, at the
     explicit exponent `α = (Re ρ + 20013 / 160000) / 2 ∈ (Re ρ, 1 / 2)`, there exists `C > 0` with
     `∀ N : ℕ, (N + 2)^α · ‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖ ≤ C`.
     Colliding this upper bound against `zeta_zero_forces_direct_bornCoefficient_sub_smooth_power_excess`
     directly excludes `riemannZeta ρ = 0` via the single Fourier mode.

3. **Unconditional `σ ≥ 1 / 3` false-positive divergence obstruction for unshifted `smoothBornCoefficient`
   (`differentiableOn_abelErrorIntegral`, `abelErrorIntegral_four_re_pos`,
   `unshifted_smoothBornCoefficient_cofinite_divergence_above_stage2_half`,
   `rh_unshifted_smoothBornCoefficient_cofinite_divergence_above_one_third`):**
   - The improper Abel-error integral `abelErrorIntegral z = ∫_{u > 2} thetaError u · primeCpowAbelKernel z u`
     is holomorphic on `{Re z > zeroReSup}` with `(abelErrorIntegral 4).re ≥ 25 / 336 > 0`.
   - Whenever `zeroReSup < 2σ < 1`, `smoothMassReal σ (N + 2) - bornMass σ N → (abelErrorIntegral (2σ)).re`.
   - On every compact `[a, b] ⊂ (139987 / 320000, 1 / 2)` unconditionally — and on every compact
     `[a, b] ⊂ [1 / 3, 1 / 2)` under `RiemannHypothesis` — outside at most finitely many `σ ∈ [a, b]`,
     `(N + 2)^α · ‖bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N‖` is unbounded for all
     `t ≠ 0` (even when `0 < |t| ≤ 184`, where `riemannZeta (σ + i t) ≠ 0`), `k₀ ≠ 0`, and `α ∈ (σ, 1 / 2)`.

4. **Constant-renormalized smooth Born mode `renormSmoothBornCoefficient` and universal critical-exponent
   equivalence (`zeta_zero_forces_renormSmoothBornCoefficient_power_excess`,
   `exists_renormSmoothBornCoefficient_power_tendsto_zero`,
   `unconditional_stage2_renormSmoothBornCoefficient_power_tendsto_zero_ge_one_third`,
   `unconditional_stage2_renormSmoothBornCoefficient_power_upper_bound`,
   `renormSmoothBornCoefficient_power_bound_iff_zeroFree_halfPlane`,
   `rh_iff_stage2_matching_renormSmoothBornCoefficient_upper_bound_above_184`):**
   - Shifting numerator and denominator of `smoothBornCoefficient` by `N`-independent constants
     `(c₁, c₀) ∈ ℂ × ℝ` preserves zero-forced unboundedness for **every** `(c₁, c₀)` on `(Re ρ, 1 / 2)`
     while restoring `(N + 2)^α · ‖bornCoefficient - renormSmoothBornCoefficient c₁ c₀‖ → 0` across
     **all** `0 < σ < 1 / 2` and **all** `α < 1 - zeroReSup` (in particular, all `α < 20013 / 160000`).
   - At any single fixed `(σ, t, k₀)` (`0 < σ < 1 / 2`, `t ≠ 0`, `k₀ ≠ 0`) and any `α₀ ∈ (0, 1 / 2]`,
     existence of power upper bounds for all `α ∈ (0, α₀)` holds if and only if `zeroReSup ≤ 1 - α₀`
     (`∀ z, 1 - α₀ < Re z → riemannZeta z ≠ 0`). Proving a matching upper bound for one exponent
     `α ∈ (Re ρ, 1 / 2)` across `20013 / 160000 ≤ Re ρ < 1 / 2`, `184 < |Im ρ|`, is unconditionally
     equivalent to `RiemannHypothesis`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn

open Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.HTGeometry
open scoped Topology BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Section 1: Global Stage-1 Zero-Abscissa Bound (`zeroReSup ≤ 139989 / 160000`) -/

/-- **Unconditional Stage-1 global zero-abscissa bound:** the supremum `_root_.RHTower.zeroReSup`
of real parts of nontrivial zeros of `riemannZeta` satisfies `zeroReSup ≤ 139989 / 160000`
(`< 16799 / 19200 < 40535 / 46328 < 20999 / 24000`). -/
theorem zeroReSup_le_stage1_vertex :
    _root_.RHTower.zeroReSup ≤ 139989 / 160000 := by
  refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun z => ?_
  by_contra hgt
  exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_stage1_vertex_lt_re
    (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy z)

/-- **Unconditional left-hand zero-free width:** `20011 / 160000 ≤ 1 - zeroReSup`
(`> 2401 / 19200 > 3001 / 24000`). -/
theorem one_sub_zeroReSup_ge_stage1_left :
    (20011 / 160000 : ℝ) ≤ 1 - _root_.RHTower.zeroReSup := by
  have h := zeroReSup_le_stage1_vertex
  linarith only [h]

/-! ### Section 2: Direct Unconditional Matching Power Upper Bound Without Prime Reconstruction -/

/-- From `_root_.RHTower.zeroReSup < θ`, extracts a uniform `thetaError` power bound
`|thetaError u| ≤ K_e * u ^ (θ - 1)` across all `u ≥ 2` with `K_e > 0`. -/
private theorem exists_thetaError_rpow_bound_of_zeroReSup_lt {θ : ℝ}
    (hθ : _root_.RHTower.zeroReSup < θ) :
    ∃ K_e : ℝ, 0 < K_e ∧ ∀ u : ℝ, 2 ≤ u → |_root_.RHTower.thetaError u| ≤ K_e * u ^ (θ - 1) := by
  have hhalf : 1 / 2 ≤ _root_.RHTower.zeroReSup := _root_.RHTower.half_le_zeroReSup
  have hθ_gt_half : 1 / 2 < θ := lt_of_le_of_lt hhalf hθ
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow hθ
  obtain ⟨C_pt, hC_pt⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set K_e : ℝ := C_psi + max C_pt 0 + 1
  have hK_pos : 0 < K_e := by
    have : 0 ≤ max C_pt 0 := le_max_right _ _
    linarith only [hC_psi0, this]
  refine ⟨K_e, hK_pos, fun u hu2 => ?_⟩
  have hu1 : 1 ≤ u := by linarith only [hu2]
  have hu_pos : 0 < u := by linarith only [hu2]
  have hpsi_b := hC_psi u hu1
  have hle1 := Chebyshev.theta_le_psi u
  have hpt_b : |Chebyshev.psi u - Chebyshev.theta u| ≤ max C_pt 0 * u ^ θ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    calc Chebyshev.psi u - Chebyshev.theta u
        ≤ C_pt * Real.sqrt u := hC_pt u
      _ ≤ max C_pt 0 * u ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _)
      _ ≤ max C_pt 0 * u ^ θ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hu1 hθ_gt_half.le) (le_max_right _ _)
  have hth_b : |Chebyshev.theta u - u| ≤ K_e * u ^ θ := by
    have htri : |Chebyshev.theta u - u| ≤
        |Chebyshev.psi u - u| + |Chebyshev.psi u - Chebyshev.theta u| := by
      rw [show Chebyshev.theta u - u =
          (Chebyshev.psi u - u) - (Chebyshev.psi u - Chebyshev.theta u) by ring]
      exact abs_sub _ _
    have huθ_nn : 0 ≤ u ^ θ := Real.rpow_nonneg hu_pos.le θ
    dsimp only [K_e]
    linarith only [htri, hpsi_b, hpt_b, huθ_nn,
      show (C_psi + max C_pt 0 + 1) * u ^ θ = C_psi * u ^ θ + max C_pt 0 * u ^ θ + u ^ θ by ring]
  have herr_eq : _root_.RHTower.thetaError u = (Chebyshev.theta u - u) / u := by
    have ht := _root_.RHTower.theta_eq_mul_thetaError hu_pos
    field_simp [hu_pos.ne']
    linarith only [ht]
  rw [herr_eq, abs_div, abs_of_pos hu_pos]
  calc |Chebyshev.theta u - u| / u
      ≤ (K_e * u ^ θ) / u := div_le_div_of_nonneg_right hth_b hu_pos.le
    _ = K_e * (u ^ θ * u ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ = K_e * u ^ (θ - 1) := by rw [← Real.rpow_add hu_pos, ← sub_eq_add_neg]

private lemma exists_pos_forall_le_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, f N ≤ C := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hf.eventually (gt_mem_nhds zero_lt_one))
  let S : ℝ := ∑ k ∈ Finset.range N₀, max (f k) 0
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨S + 1, by linarith only [hS_nn], fun N => ?_⟩
  by_cases hlt : N < N₀
  · have hmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr hlt
    have hle_S : max (f N) 0 ≤ S :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) hmem
    have hle_max : f N ≤ max (f N) 0 := le_max_left _ _
    linarith only [hle_max, hle_S]
  · have h1 : f N < 1 := hN₀ N (not_lt.mp hlt)
    linarith only [h1, hS_nn]

private theorem primeSum_sub_smoothPrimeSum_eq_abel {σ t : ℝ} (k : ℤ) {N : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    let xN : ℝ := ((N + 2 : ℕ) : ℝ)
    let s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
    ((∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) - smoothPrimeSum s xN =
      _root_.RHTower.primeCpowAbelPrimitive s xN * (_root_.RHTower.thetaError xN : ℂ) -
        ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel s u) ∧
    ((bornMass σ N : ℂ) - smoothPrimeSum s₀ xN =
      _root_.RHTower.primeCpowAbelPrimitive s₀ xN * (_root_.RHTower.thetaError xN : ℂ) -
        ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel s₀ u) := by
  intro xN s s₀
  have hx2 : 2 ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 2 ≤ N + 2)
  have hs_re : s.re = 2 * σ := by
    simp only [s, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]; ring
  have hs0_re : s₀.re = 2 * σ := by simp [s₀]
  have hs_ne0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
  have hs0_ne0 : s₀ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have hs0_ne1 : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have hpr : primes N = insert 2 ((Finset.Ioc 2 (N + 2)).filter Nat.Prime) := by
    ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩; by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, hp⟩
  constructor
  · have hsum_cpow : ∀ p : ℕ, 0 < p →
        (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k) = (p : ℂ) ^ (-s) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
      rw [bornWeight, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, phase, Circle.coe_exp,
        ← Complex.exp_int_mul, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hp_ne, hlog]
      congr 1; dsimp only [s]; push_cast; ring
    have hps_eq : (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) =
        (2 : ℂ) ^ (-s) + _root_.RHTower.primeCpowSumIoc s xN := by
      rw [hpr, Finset.sum_insert (by simp)]
      congr 1
      · exact hsum_cpow 2 (by norm_num)
      · rw [_root_.RHTower.primeCpowSumIoc, show ⌊xN⌋₊ = N + 2 by dsimp only [xN]; exact Nat.floor_natCast _,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime
        · rw [if_pos hp, if_pos hp]; exact hsum_cpow p hp.pos
        · rw [if_neg hp, if_neg hp]
    rw [hps_eq, smoothPrimeSum]
    have hm := _root_.RHTower.primeCpowSumIoc_sub_main hs_ne0 hs_ne1 hx2
    linear_combination hm
  · have hsum_cpow0 : ∀ p : ℕ, 0 < p → (bornWeight σ p : ℂ) = (p : ℂ) ^ (-s₀) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
      rw [bornWeight, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp,
        Complex.cpow_def_of_ne_zero hp_ne, hlog]
      congr 1; dsimp only [s₀]; push_cast; ring
    have hps0_eq : (bornMass σ N : ℂ) =
        (2 : ℂ) ^ (-s₀) + _root_.RHTower.primeCpowSumIoc s₀ xN := by
      rw [bornMass, Complex.ofReal_sum, hpr, Finset.sum_insert (by simp)]
      congr 1
      · exact hsum_cpow0 2 (by norm_num)
      · rw [_root_.RHTower.primeCpowSumIoc, show ⌊xN⌋₊ = N + 2 by dsimp only [xN]; exact Nat.floor_natCast _,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime
        · rw [if_pos hp, if_pos hp]; exact hsum_cpow0 p hp.pos
        · rw [if_neg hp, if_neg hp]
    rw [hps0_eq, smoothPrimeSum]
    have hm := _root_.RHTower.primeCpowSumIoc_sub_main hs0_ne0 hs0_ne1 hx2
    linear_combination hm

/-- **Direct power-law convergence of unshifted `bornCoefficient - smoothBornCoefficient` below
`min(1 - zeroReSup, 1 - 2σ)`:** for every `0 < σ < 1 / 2`, `t ∈ ℝ`, `k ∈ ℤ`, and
`α < min(1 - zeroReSup, 1 - 2σ)`, `(N + 2)^α · ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖ → 0`
as `N → ∞` directly from complex Abel summation without reconstructing `θ(x)` from the mode. -/
theorem bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (t : ℝ) (k : ℤ)
    {α : ℝ} (hα : α < min (1 - _root_.RHTower.zeroReSup) (1 - 2 * σ)) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖) atTop (𝓝 0) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  let x : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto x atTop atTop := by
    simpa only [x, Nat.cast_add, Nat.cast_ofNat] using
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  let sc : ℕ → ℝ := fun N => a * Real.log (x N) / (x N) ^ a
  let s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I
  let s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
  let U : ℕ → ℂ := fun N =>
    (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) * (sc N : ℂ)
  let U_sm : ℕ → ℂ := fun N => smoothPrimeSum s (x N) * (sc N : ℂ)
  let V : ℕ → ℂ := fun N => (bornMass σ N : ℂ) * (sc N : ℂ)
  let V_sm : ℕ → ℂ := fun N => smoothPrimeSum s₀ (x N) * (sc N : ℂ)
  have hrem_pow : ∀ {α' : ℝ}, α' < min (1 - _root_.RHTower.zeroReSup) (1 - 2 * σ) →
      ∀ z : ℂ, z.re = 2 * σ →
      Tendsto (fun N : ℕ =>
        (x N) ^ α' *
          ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) * (_root_.RHTower.thetaError (x N) : ℂ) -
            ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel z u‖ * sc N) atTop (𝓝 0) := by
    intro α' hα' z hz_re
    set m₀ : ℝ := min (1 - _root_.RHTower.zeroReSup) (1 - 2 * σ) with hm₀_def
    have hα'_lt_1Θ : α' < 1 - _root_.RHTower.zeroReSup := lt_of_lt_of_le hα' (min_le_left _ _)
    have hα'_lt_a : α' < 1 - 2 * σ := lt_of_lt_of_le hα' (min_le_right _ _)
    set θ : ℝ := 1 - (α' + m₀) / 2 with hθ_def
    have hθ_gt_sup : _root_.RHTower.zeroReSup < θ := by
      have hm1 : m₀ ≤ 1 - _root_.RHTower.zeroReSup := min_le_left _ _
      linarith only [hθ_def, hα'_lt_1Θ, hm1]
    have hθ_gt_2σ : 2 * σ < θ := by
      have hm2 : m₀ ≤ 1 - 2 * σ := min_le_right _ _
      linarith only [hθ_def, hα'_lt_a, hm2]
    set ε' : ℝ := ((1 - θ) - α') / 2 with hε'_def
    have hε'_pos : 0 < ε' := by linarith only [hε'_def, hθ_def, hα']
    obtain ⟨K_e', hK_e'_pos, htheta_err'⟩ := exists_thetaError_rpow_bound_of_zeroReSup_lt hθ_gt_sup
    set p : ℝ := θ - 2 * σ with hp_def
    have hp_pos : 0 < p := by linarith only [hp_def, hθ_gt_2σ]
    set Cz : ℝ := ‖z‖ + 1 / Real.log 2
    have hCz_pos : 0 < Cz := add_pos_of_nonneg_of_pos (norm_nonneg _)
      (div_pos zero_lt_one (Real.log_pos (by norm_num)))
    set K_tot : ℝ := a * K_e' + a * K_e' * Cz / (p * Real.log 2)
    have hmaj_z : Tendsto (fun N : ℕ =>
        K_tot * (Real.log (x N) / (x N) ^ ε') * (x N) ^ (-ε')) atTop (𝓝 0) := by
      have h1 := ((isLittleO_log_rpow_atTop hε'_pos).tendsto_div_nhds_zero.comp hx_top).const_mul K_tot
      have h2 := (tendsto_rpow_neg_atTop hε'_pos).comp hx_top
      have hm := h1.mul h2
      rw [mul_zero] at hm
      exact hm.congr fun N => by dsimp only [Function.comp_apply]
    refine squeeze_zero' (by
      filter_upwards [eventually_ge_atTop 2] with N _
      have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hsc_nn : 0 ≤ sc N :=
        div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
          (Real.rpow_nonneg (by linarith only [hx2]) a)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hx2]) α') (norm_nonneg _)) hsc_nn)
      ?_ hmaj_z
    filter_upwards [eventually_ge_atTop 2] with N _
    have hx4 : 4 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 4 ≤ N + 2)
    have hx2 : 2 ≤ x N := by linarith only [hx4]
    have hx1 : 1 < x N := by linarith only [hx4]
    have hx_pos : 0 < x N := zero_lt_one.trans hx1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogx_ge1 : 1 ≤ Real.log (x N) := by
      have hexp4 : Real.exp 1 ≤ x N := by have := Real.exp_one_lt_d9; linarith only [this, hx4]
      have h := Real.log_le_log (Real.exp_pos 1) hexp4
      rwa [Real.log_exp] at h
    have hbnd1 : ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) *
        (_root_.RHTower.thetaError (x N) : ℂ)‖ ≤ K_e' * (x N) ^ p := by
      rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive hx1, Complex.norm_real,
        Real.norm_eq_abs, show 1 - z.re = a by linarith only [hz_re, ha_def]]
      have h1 : (x N) ^ a / Real.log (x N) * |_root_.RHTower.thetaError (x N)| ≤
          (x N) ^ a / Real.log (x N) * (K_e' * (x N) ^ (θ - 1)) :=
        mul_le_mul_of_nonneg_left (htheta_err' (x N) hx2) (by positivity)
      have h2 : (x N) ^ a / Real.log (x N) * (K_e' * (x N) ^ (θ - 1)) =
          K_e' * (x N) ^ p / Real.log (x N) := by
        have hp_add : a + (θ - 1) = p := by linarith only [ha_def, hp_def]
        rw [show (x N) ^ a / Real.log (x N) * (K_e' * (x N) ^ (θ - 1)) =
            K_e' * ((x N) ^ a * (x N) ^ (θ - 1)) / Real.log (x N) by ring,
          ← Real.rpow_add hx_pos, hp_add]
      exact (h1.trans_eq h2).trans (div_le_self (by positivity) hlogx_ge1)
    have hrpow_int : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 2 (x N) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0; linarith only [hu.1])).intervalIntegrable_of_Icc hx2
    have hrpow_val : (∫ u in (2 : ℝ)..(x N), u ^ (p - 1)) ≤ (x N) ^ p / p := by
      have hd : ∀ u ∈ Set.uIcc 2 (x N), HasDerivAt (fun y : ℝ => y ^ p / p) (u ^ (p - 1)) u := by
        intro u hu; rw [Set.uIcc_of_le hx2] at hu
        have hu0 : 0 < u := by linarith only [hu.1]
        have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu0.ne')).div_const p
        rwa [mul_div_cancel_left₀ _ hp_pos.ne'] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hrpow_int]
      have h2_nn : 0 ≤ (2 : ℝ) ^ p / p := by positivity
      linarith only [h2_nn]
    have hbnd2 : ‖∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
        _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        (K_e' * Cz / Real.log 2) * ((x N) ^ p / p) := by
      have hmono := intervalIntegral.integral_mono_on hx2
        (_root_.RHTower.intervalIntegrable_thetaError_mul_primeCpowAbelKernel z hx2).norm
        (hrpow_int.const_mul (K_e' * Cz / Real.log 2)) fun u hu => by
          have hu2 : 2 ≤ u := hu.1
          have hu_pos : 0 < u := by linarith only [hu2]
          have hlog_ge : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two hu2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have he := htheta_err' u hu2
          have hK := _root_.RHTower.norm_primeCpowAbelKernel_le z hu2
          rw [hz_re] at hK
          have hlog_div : u ^ (-(2 * σ)) / Real.log u ≤ u ^ (-(2 * σ)) / Real.log 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hlog2_pos hlog_ge
          calc |_root_.RHTower.thetaError u| * ‖_root_.RHTower.primeCpowAbelKernel z u‖
              ≤ (K_e' * u ^ (θ - 1)) * (Cz * (u ^ (-(2 * σ)) / Real.log 2)) :=
                mul_le_mul he (hK.trans (mul_le_mul_of_nonneg_left hlog_div hCz_pos.le))
                  (norm_nonneg _) (by positivity)
            _ = (K_e' * Cz / Real.log 2) * (u ^ (θ - 1) * u ^ (-(2 * σ))) := by ring
            _ = (K_e' * Cz / Real.log 2) * u ^ (p - 1) := by
                  rw [← Real.rpow_add hu_pos]; congr 2; linarith only [hp_def]
      rw [intervalIntegral.integral_const_mul] at hmono
      exact (intervalIntegral.norm_integral_le_integral_norm hx2).trans
        (hmono.trans (mul_le_mul_of_nonneg_left hrpow_val (by positivity)))
    have htot : ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) *
        (_root_.RHTower.thetaError (x N) : ℂ) -
        ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        (K_e' + K_e' * Cz / (p * Real.log 2)) * (x N) ^ p :=
      (norm_sub_le _ _).trans ((add_le_add hbnd1 hbnd2).trans_eq (by ring))
    dsimp only [sc]
    have hpow_id : (x N) ^ α' * (x N) ^ p / (x N) ^ a = (1 / (x N) ^ ε') * (x N) ^ (-ε') := by
      rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
        ← Real.rpow_add hx_pos, one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1
      linarith only [hp_def, ha_def, hε'_def]
    calc (x N) ^ α' *
          ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) *
              (_root_.RHTower.thetaError (x N) : ℂ) -
            ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel z u‖ *
            (a * Real.log (x N) / (x N) ^ a)
        ≤ (x N) ^ α' * ((K_e' + K_e' * Cz / (p * Real.log 2)) * (x N) ^ p) *
            (a * Real.log (x N) / (x N) ^ a) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hx_pos.le _)) (by positivity)
      _ = K_tot * Real.log (x N) * ((x N) ^ α' * (x N) ^ p / (x N) ^ a) := by
            dsimp only [K_tot]; ring
      _ = K_tot * (Real.log (x N) / (x N) ^ ε') * (x N) ^ (-ε') := by
            rw [hpow_id]; ring
  have hs_re : s.re = 2 * σ := by
    simp only [s, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]; ring
  have hs0_re : s₀.re = 2 * σ := by simp [s₀]
  have hU_diff : Tendsto (fun N : ℕ => (x N) ^ α * ‖U N - U_sm N‖) atTop (𝓝 0) := by
    refine (hrem_pow hα s hs_re).congr fun N => ?_
    obtain ⟨hid, _⟩ := primeSum_sub_smoothPrimeSum_eq_abel (t := t) k (N := N) hσ0 hσ1
    dsimp only [U, U_sm, sc]
    have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
    have hsc_pos : 0 ≤ a * Real.log (x N) / (x N) ^ a :=
      div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
        (Real.rpow_nonneg (by linarith only [hx2]) a)
    rw [← sub_mul, hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos]; ring
  have hV_diff_any : ∀ {α' : ℝ}, α' < min (1 - _root_.RHTower.zeroReSup) (1 - 2 * σ) →
      Tendsto (fun N : ℕ => (x N) ^ α' * ‖V N - V_sm N‖) atTop (𝓝 0) := by
    intro α' hα'
    refine (hrem_pow hα' s₀ hs0_re).congr fun N => ?_
    obtain ⟨_, hid⟩ := primeSum_sub_smoothPrimeSum_eq_abel (t := t) k (N := N) hσ0 hσ1
    dsimp only [V, V_sm, sc]
    have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
    have hsc_pos : 0 ≤ a * Real.log (x N) / (x N) ^ a :=
      div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
        (Real.rpow_nonneg (by linarith only [hx2]) a)
    rw [← sub_mul, hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos]; ring
  have hV_diff := hV_diff_any hα
  have hV_lim : Tendsto V atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    have hc := (Complex.continuous_ofReal.tendsto 1).comp hm
    rw [Complex.ofReal_one] at hc
    refine hc.congr fun N => ?_
    dsimp only [Function.comp_apply, V, sc, x]
    have hcut : cutoff ((N + 2 : ℕ) : ℝ) = N := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, ← Complex.ofReal_mul, mul_div_assoc]
    have hsum_eq : (∑ p ∈ primes N, (p : ℝ) ^ (a - 1)) = ∑ p ∈ primes N, bornWeight σ p :=
      Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    rw [hsum_eq]
  have hmin_pos : 0 < min (1 - _root_.RHTower.zeroReSup) (1 - 2 * σ) := by
    have hΘ : _root_.RHTower.zeroReSup ≤ 139989 / 160000 := zeroReSup_le_stage1_vertex
    exact lt_min (by linarith only [hΘ]) ha0
  have hV_sm_lim : Tendsto V_sm atTop (𝓝 1) := by
    have h0 : Tendsto (fun N => V N - V_sm N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hd := hV_diff_any hmin_pos
      simpa only [Real.rpow_zero, one_mul] using hd
    have hsub := hV_lim.sub h0
    rw [sub_zero] at hsub
    exact hsub.congr fun N => sub_sub_cancel (V N) (V_sm N)
  have hU_bdd : ∀ N : ℕ, ‖U N‖ ≤ ‖V N‖ := by
    intro N
    dsimp only [U, V]
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [bornMass, Complex.ofReal_sum]
    refine (norm_sum_le _ _).trans ?_
    have hpos_sum : 0 ≤ ∑ p ∈ primes N, bornWeight σ p :=
      Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hpos_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hph_n : ‖(phase t p : ℂ) ^ (-k)‖ = 1 := by
      rw [norm_zpow, Circle.norm_coe, one_zpow]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
  have hmaj : Tendsto (fun N : ℕ =>
      ((x N) ^ α * ‖U N - U_sm N‖ * ‖V N‖ +
        ‖V N‖ * ((x N) ^ α * ‖V N - V_sm N‖)) /
        (‖V N‖ * ‖V_sm N‖)) atTop (𝓝 0) := by
    have hnum := (hU_diff.mul hV_lim.norm).add (hV_lim.norm.mul hV_diff)
    have hden := hV_lim.norm.mul hV_sm_lim.norm
    rw [norm_one, mul_one, mul_zero, add_zero] at hnum
    rw [norm_one, mul_one] at hden
    have hq := hnum.div hden one_ne_zero
    rwa [zero_div] at hq
  refine squeeze_zero' (by
    filter_upwards [eventually_ge_atTop 0] with N _
    exact mul_nonneg (Real.rpow_nonneg (by positivity) α) (norm_nonneg _)) ?_ hmaj
  filter_upwards [hV_sm_lim.eventually_ne one_ne_zero] with N hVsm_ne
  have hx1 : 1 < x N := by dsimp only [x]; exact_mod_cast (by omega : 1 < N + 2)
  have hlog_pos : 0 < Real.log (x N) := Real.log_pos hx1
  have hxa_pos : 0 < (x N) ^ a := Real.rpow_pos_of_pos (zero_lt_one.trans hx1) a
  have hsc_ne : (sc N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (mul_pos ha0 hlog_pos) hxa_pos).ne'
  have hbm_pos : 0 < bornMass σ N := by
    apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
    exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
  have hV_ne : V N ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hbm_pos.ne') hsc_ne
  have hbc_quot : bornCoefficient σ t k N = U N / V N := by
    rw [bornCoefficient_eq_sum]; dsimp only [U, V]; rw [mul_div_mul_right _ _ hsc_ne]
  have hsm_quot : smoothBornCoefficient σ t k N = U_sm N / V_sm N := by
    rw [smoothBornCoefficient]; dsimp only [U_sm, V_sm, s, s₀, x]
    rw [mul_div_mul_right _ _ hsc_ne]
  have hdiff_quot : U N / V N - U_sm N / V_sm N =
      ((U N - U_sm N) * V N + U N * (V_sm N - V N)) / (V N * V_sm N) := by
    field_simp [hV_ne, hVsm_ne]; ring
  rw [hbc_quot, hsm_quot, hdiff_quot, norm_div, norm_mul, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hxα_nn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
  calc ((N + 2 : ℕ) : ℝ) ^ α * ‖(U N - U_sm N) * V N + U N * (V_sm N - V N)‖
      ≤ ((N + 2 : ℕ) : ℝ) ^ α *
          (‖(U N - U_sm N) * V N‖ + ‖U N * (V_sm N - V N)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hxα_nn
    _ ≤ ((N + 2 : ℕ) : ℝ) ^ α *
          (‖U N - U_sm N‖ * ‖V N‖ + ‖V N‖ * ‖V N - V_sm N‖) := by
        rw [norm_mul (U N - U_sm N), norm_mul (U N), norm_sub_rev (V_sm N) (V N)]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU_bdd N) (norm_nonneg _))) hxα_nn
    _ = _ := by dsimp only [x]; ring

/-- **Unconditional power-scaled convergence of `bornCoefficient - smoothBornCoefficient` across
`0 < σ < 20011 / 160000`:** for every `σ ∈ (0, 20011 / 160000)`, `t ∈ ℝ`, `k ∈ ℤ`, and
`α < 20011 / 160000`, `(N + 2)^α · ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖ → 0`. -/
theorem unconditional_matching_bornCoefficient_power_tendsto_zero
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_hi : σ < 20011 / 160000) (t : ℝ) (k : ℤ)
    {α : ℝ} (hα : α < 20011 / 160000) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖) atTop (𝓝 0) := by
  have h1Θ := one_sub_zeroReSup_ge_stage1_left
  refine bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min hσ0 (by linarith only [hσ_hi]) t k ?_
  exact lt_min (lt_of_lt_of_le hα h1Θ) (by linarith only [hσ_hi, hα])

/-- **Unconditional matching power-scaled upper bound for one exponent between `Re ρ` and `1 / 2`:**
for every `ρ ∈ ℂ` in `0 < Re ρ < 20011 / 160000` and every `k₀ ∈ ℤ`, the explicit midpoint exponent
`α = (Re ρ + 20011 / 160000) / 2` satisfies `Re ρ < α < 1 / 2`, converges to `0` when multiplying
`‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖`, and obeys a uniform
positive upper bound `≤ C` across all `N : ℕ` without reconstructing `θ(x)` from the mode. -/
theorem unconditional_matching_bornCoefficient_power_upper_bound
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ_hi : ρ.re < 20011 / 160000) (k₀ : ℤ) :
    let α : ℝ := (ρ.re + 20011 / 160000) / 2
    ρ.re < α ∧ α < 1 / 2 ∧
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ,
        ((N + 2 : ℕ) : ℝ) ^ α *
          ‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖ ≤ C := by
  intro α
  have hα_lo : ρ.re < α := by dsimp only [α]; linarith only [hρ_hi]
  have hα_st : α < 20011 / 160000 := by dsimp only [α]; linarith only [hρ_hi]
  have hα_hi : α < 1 / 2 := by linarith only [hα_st]
  have hlim := unconditional_matching_bornCoefficient_power_tendsto_zero hρ0 hρ_hi ρ.im k₀ hα_st
  exact ⟨hα_lo, hα_hi, hlim, exists_pos_forall_le_of_tendsto_zero hlim⟩

/-- **Under `RiemannHypothesis`, unshifted `smoothBornCoefficient` admits a matching exponent
`α ∈ (σ, 1 / 2)` across `0 < σ < 1 / 3` (widening `0 < σ ≤ 1 / 4` to the sharp `1 / 3` threshold):**
for every `0 < σ < 1 / 3`, `t ∈ ℝ`, and `k ∈ ℤ`, setting `α = (σ + min (1 / 2) (1 - 2 * σ)) / 2`
gives `σ < α < 1 / 2` and `(N + 2)^α · ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖ ≤ C`
for all `N : ℕ`. -/
theorem rh_one_third_matching_bornCoefficient_power_upper_bound (hRH : RiemannHypothesis)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_third : σ < 1 / 3) (t : ℝ) (k : ℤ) :
    let α : ℝ := (σ + min (1 / 2) (1 - 2 * σ)) / 2
    σ < α ∧ α < 1 / 2 ∧
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ,
        ((N + 2 : ℕ) : ℝ) ^ α *
          ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖ ≤ C := by
  intro α
  have hΘ_le : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
    refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun q => ?_
    have hζ := _root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q
    have htriv : ¬∃ n : ℕ, (q.1 : ℂ) = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hre : 0 < (q.1 : ℂ).re := _root_.RHTower.xiZeroCopy_re_pos q
      rw [hn] at hre; simp at hre; linarith
    have hne1 : (q.1 : ℂ) ≠ 1 := fun h1 => by
      have hlt : (q.1 : ℂ).re < 1 := _root_.RHTower.xiZeroCopy_re_lt_one q
      rw [h1] at hlt; norm_num at hlt
    exact (hRH (q.1 : ℂ) hζ htriv hne1).le
  have hm_gt : σ < min (1 / 2) (1 - 2 * σ) := lt_min (by linarith only [hσ_third]) (by linarith only [hσ_third])
  have hα_lo : σ < α := by dsimp only [α]; linarith only [hm_gt]
  have hα_lt_m : α < min (1 / 2) (1 - 2 * σ) := by dsimp only [α]; linarith only [hm_gt]
  have hα_hi : α < 1 / 2 := lt_of_lt_of_le hα_lt_m (min_le_left _ _)
  have hα_min : α < min (1 - _root_.RHTower.zeroReSup) (1 - 2 * σ) :=
    lt_min (lt_of_lt_of_le hα_hi (by linarith only [hΘ_le]))
      (lt_of_lt_of_le hα_lt_m (min_le_right _ _))
  have hlim := bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min hσ0
    (by linarith only [hσ_third]) t k hα_min
  exact ⟨hα_lo, hα_hi, hlim, exists_pos_forall_le_of_tendsto_zero hlim⟩

/-- **Unconditional left-zero exclusion via the matching single-mode power upper bound:**
for every `ρ ∈ ℂ` with `0 < Re ρ < 1 / 2` and either `Re ρ < 20011 / 160000` (at all heights) or
`|Im ρ| ≤ 184`, `riemannZeta ρ ≠ 0`, proved on `0 < Re ρ < 20011 / 160000` directly by colliding
`unconditional_matching_bornCoefficient_power_upper_bound` at `k₀ = 1` against
`zeta_zero_forces_direct_bornCoefficient_sub_smooth_power_excess`. -/
theorem unconditional_left_zero_exclusion_via_matching_mode_power_bound
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1 / 2)
    (hreg : ρ.re < 20011 / 160000 ∨ |ρ.im| ≤ 184) :
    riemannZeta ρ ≠ 0 := by
  rcases hreg with hsub | hlow
  · intro hζ
    obtain ⟨hα_lo, hα_hi, _, C, hC_pos, hC_le⟩ :=
      unconditional_matching_bornCoefficient_power_upper_bound hρ0 hsub 1
    obtain ⟨φ, _, hφ_gt⟩ :=
      zeta_zero_forces_direct_bornCoefficient_sub_smooth_power_excess
        hρ0 hρ1 hζ one_ne_zero hα_lo hα_hi hC_pos
    exact (lt_irrefl C) ((hφ_gt 0).trans_le (hC_le (φ 0)))
  · exact (GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
      hρ0 (by linarith only [hρ1]) hρ1.ne hlow).1

/-! ### Section 3: Constant-Renormalized Smooth Born Mode & Generalized Dyadic Step Extraction -/

/-- **Constant-renormalized smooth Born Fourier mode:** shifts numerator and denominator of
`smoothBornCoefficient σ t k N` by `N`-independent constants `(c₁, c₀) ∈ ℂ × ℝ`, eliminating
the lower-endpoint (`u = 2`) improper Abel-integral offset across `1 / 3 ≤ σ < 1 / 2` while
cancelling identically in every step difference `(n + 2) ↦ (n + 3)`. -/
def renormSmoothBornCoefficient (c₁ : ℂ) (c₀ : ℝ) (σ t : ℝ) (k : ℤ) (N : ℕ) : ℂ :=
  (smoothPrimeSum (((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I) ((N + 2 : ℕ) : ℝ) + c₁) /
    (smoothPrimeSum ((2 * σ : ℝ) : ℂ) ((N + 2 : ℕ) : ℝ) + (c₀ : ℂ))

@[simp]
theorem renormSmoothBornCoefficient_zero (σ t : ℝ) (k : ℤ) (N : ℕ) :
    renormSmoothBornCoefficient 0 0 σ t k N = smoothBornCoefficient σ t k N := by
  simp [renormSmoothBornCoefficient, smoothBornCoefficient]

private def smoothMassRealC (c₀ : ℝ) (σ x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(2 * σ)) +
    x ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log x) -
    ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
    (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) +
    1 / (1 - 2 * σ) * (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) + c₀

private theorem ofReal_smoothMassRealC (c₀ : ℝ) {σ : ℝ} (_hσ1 : σ < 1 / 2) {x : ℝ} (hx2 : 2 ≤ x) :
    (smoothMassRealC c₀ σ x : ℂ) = smoothPrimeSum ((2 * σ : ℝ) : ℂ) x + (c₀ : ℂ) := by
  have hcpow : ∀ (y : ℝ) (r : ℝ), 0 < y → ((y ^ r : ℝ) : ℂ) = (y : ℂ) ^ (r : ℂ) := fun y r hy =>
    Complex.ofReal_cpow hy.le r
  unfold smoothMassRealC smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
    _root_.RHTower.primeCpowAbelPrimitive _root_.RHTower.primeCpowLogSqIntegral
  have hx_pos : 0 < x := by linarith only [hx2]
  have hint_eq : ((∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2 : ℝ) : ℂ) =
      ∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ) ^ 2 := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx2] at hu
    have hu_pos : 0 < u := by linarith only [hu.1]
    rw [Complex.ofReal_div, hcpow u (-(2 * σ)) hu_pos, Complex.ofReal_neg, Complex.ofReal_pow]
  push_cast
  rw [hint_eq, hcpow 2 (-(2 * σ)) zero_lt_two, hcpow 2 (1 - 2 * σ) zero_lt_two,
    hcpow x (1 - 2 * σ) hx_pos]
  simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

private theorem smoothPrimeSum_sub_eq_integral' {s : ℂ} (hs1 : s ≠ 1) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothPrimeSum s y - smoothPrimeSum s x =
      ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hI1 : IntervalIntegrable (fun u : ℝ =>
      (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume x y := by
    have hc : ContinuousOn (fun u : ℝ =>
        (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
          (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) (Icc 2 y) :=
      (continuousOn_const.mul _root_.RHTower.continuousOn_cpow_div_log).sub
        _root_.RHTower.continuousOn_cpow_div_log_sq
    exact (hc.mono (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI_main : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume x y :=
    (_root_.RHTower.continuousOn_cpow_div_log.mono
      (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI2_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume a b :=
    fun a b ha hab =>
      (_root_.RHTower.continuousOn_cpow_div_log_sq.mono
        (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => _root_.RHTower.hasDerivAt_primeCpowAbelPrimitive hs1
      (by rw [Set.uIcc_of_le hxy] at hu; linarith only [hx2, hu.1])) hI1
  have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
    (hI2_all 2 x le_rfl hx2) (hI2_all x y hx2 hxy)
  have hsub_int : (∫ u in x..y,
      ((1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2)) =
      (1 - s) * (∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2 := by
    rw [intervalIntegral.integral_sub (hI_main.const_mul (1 - s)) (hI2_all x y hx2 hxy),
      intervalIntegral.integral_const_mul]
  rw [hsub_int] at hftc
  unfold smoothPrimeSum _root_.RHTower.primeCpowLogSqIntegral
  rw [← hsplit_int]
  have hpy : (y : ℂ) ^ (1 - s) / ((1 - s) * (Real.log y : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s y / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log y : ℂ) (1 - s)]
  have hpx : (x : ℂ) ^ (1 - s) / ((1 - s) * (Real.log x : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s x / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log x : ℂ) (1 - s)]
  rw [hpy, hpx]
  field_simp [h1s]
  linear_combination -hftc

private theorem smoothMassRealC_sub_eq_integral (c₀ : ℝ) {σ : ℝ} (hσ1 : σ < 1 / 2) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothMassRealC c₀ σ y - smoothMassRealC c₀ σ x =
      ∫ u in x..y, u ^ (-(2 * σ)) / Real.log u := by
  have hy2 : 2 ≤ y := hx2.trans hxy
  have hs0_ne1 : ((2 * σ : ℝ) : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hσ1]
  have hc := smoothPrimeSum_sub_eq_integral' hs0_ne1 hx2 hxy
  have hdiff : ((smoothMassRealC c₀ σ y - smoothMassRealC c₀ σ x : ℝ) : ℂ) =
      smoothPrimeSum ((2 * σ : ℝ) : ℂ) y - smoothPrimeSum ((2 * σ : ℝ) : ℂ) x := by
    rw [Complex.ofReal_sub, ofReal_smoothMassRealC c₀ hσ1 hy2, ofReal_smoothMassRealC c₀ hσ1 hx2]
    ring
  rw [← hdiff] at hc
  have hint_c : (∫ u in x..y, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ)) =
      ((∫ u in x..y, u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hxy] at hu
    have hu_pos : 0 < u := by linarith only [hx2, hu.1]
    rw [Complex.ofReal_div, Complex.ofReal_cpow hu_pos.le, Complex.ofReal_neg]
  rw [hint_c] at hc
  exact Complex.ofReal_inj.mp hc

private theorem div_le_div_of_le_of_le' {a b c d : ℝ}
    (hc : 0 ≤ c) (hac : a ≤ c) (hd : 0 < d) (hdb : d ≤ b) :
    a / b ≤ c / d :=
  (div_le_div_of_nonneg_right hac (hd.trans_le hdb).le).trans
    (div_le_div_of_nonneg_left hc hd hdb)

private theorem sum_Ico_diff_mul_eq' {α : Type*} [CommRing α] (f g : ℕ → α) {m K : ℕ} (hmK : m ≤ K) :
    ∑ n ∈ Finset.Ico m K, (f (n + 1) - f n) * g n =
      f K * g K - f m * g m - ∑ n ∈ Finset.Ico m K, f (n + 1) * (g (n + 1) - g n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK
  induction d with
  | zero => simp
  | succ d ih =>
    have hmd : m ≤ m + d := by omega
    rw [show m + (d + 1) = (m + d) + 1 by omega,
      Finset.sum_Ico_succ_top hmd, Finset.sum_Ico_succ_top hmd, ih hmd]
    ring

private theorem neg_log_one_sub_sub_le_sq' {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    |-Real.log (1 - u) - u| ≤ u ^ 2 := by
  have hint1 : IntervalIntegrable (fun y : ℝ => y / (1 - y)) volume 0 u := by
    refine (ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id) ?_).intervalIntegrable_of_Icc hu0
    intro y hy; dsimp only [Pi.sub_apply, id]; linarith only [hy.2, hu_half]
  have hint2 : IntervalIntegrable (fun y : ℝ => 2 * y) volume 0 u :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 u
  have hderiv1 : ∀ y ∈ Set.uIcc 0 u,
      HasDerivAt (fun x : ℝ => -Real.log (1 - x) - x) (y / (1 - y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hu0] at hy
    have h1y : 0 < 1 - y := by linarith only [hy.2, hu_half]
    have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) y := by
      have h0 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) y :=
        (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)
      exact h0.congr_deriv (by ring)
    have hd := ((hd_sub.log h1y.ne').neg).sub (hasDerivAt_id' y)
    refine hd.congr_deriv ?_
    field_simp [h1y.ne']; ring
  have hval1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint1
  simp only [sub_zero, Real.log_one, neg_zero] at hval1
  have hderiv2 : ∀ y ∈ Set.uIcc 0 u, HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y :=
    fun y _ => ((hasDerivAt_id' y).pow 2).congr_deriv (by norm_num)
  have hval2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint2
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hval2
  have hnonneg : 0 ≤ -Real.log (1 - u) - u := by
    rw [← hval1]
    exact intervalIntegral.integral_nonneg hu0 fun y hy =>
      div_nonneg hy.1 (by linarith only [hy.2, hu_half])
  have hle : -Real.log (1 - u) - u ≤ u ^ 2 := by
    rw [← hval1, ← hval2]
    refine intervalIntegral.integral_mono_on hu0 hint1 hint2 fun y hy => ?_
    have h1y : 1 / 2 ≤ 1 - y := by linarith only [hy.2, hu_half]
    calc y / (1 - y) ≤ y / (1 / 2) := div_le_div_of_nonneg_left hy.1 (by norm_num) h1y
      _ = 2 * y := by ring
  rw [abs_of_nonneg hnonneg]
  exact hle

private theorem abs_exp_sub_one_le_two_abs' {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.exp r - 1| ≤ 2 * |r| := by
  have hexp_half_lt2 : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      have := Real.exp_one_lt_d9
      linarith only [this]
    nlinarith only [hsq, Real.exp_pos (1 / 2)]
  rcases le_total 0 r with hr0 | hr0
  · have hr_half : r ≤ 1 / 2 := (le_abs_self r).trans hr
    have hint1 : IntervalIntegrable Real.exp volume 0 r := Real.continuous_exp.intervalIntegrable 0 r
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => Real.hasDerivAt_exp y) hint1
    rw [Real.exp_zero] at hval
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hr0)), abs_of_nonneg hr0, ← hval]
    have hmono := intervalIntegral.integral_mono_on hr0 hint1
      (intervalIntegrable_const (c := (2 : ℝ))) fun y hy =>
        (Real.exp_le_exp.mpr (hy.2.trans hr_half)).trans hexp_half_lt2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  · set u : ℝ := -r
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [hr0]
    have hint1 : IntervalIntegrable (fun y : ℝ => Real.exp (-y)) volume 0 u :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 u
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -Real.exp (-x))
      (f' := fun x : ℝ => Real.exp (-x))
      (fun y _ => by
        have h0 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-y) * (-1))) y :=
          ((hasDerivAt_id' y).neg.exp).neg
        exact h0.congr_deriv (by ring)) hint1
    simp only [neg_zero, Real.exp_zero] at hval
    have h1_sub : 1 - Real.exp r = ∫ y in (0 : ℝ)..u, Real.exp (-y) := by
      dsimp only [u] at hval; rw [neg_neg] at hval; linarith only [hval]
    have hle1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr0
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1), show |r| = u by
      dsimp only [u]; rw [abs_of_nonpos hr0], h1_sub]
    have hmono := intervalIntegral.integral_mono_on hu0 hint1
      (intervalIntegrable_const (c := (1 : ℝ))) fun y hy =>
        Real.exp_le_one_iff.mpr (by linarith only [hy.1])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
    linarith only [hmono, hu0]

private theorem norm_exp_I_sub_le' (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  wlog hle : θ₂ ≤ θ₁ generalizing θ₁ θ₂
  · rw [norm_sub_rev, abs_sub_comm]
    exact this θ₂ θ₁ (le_of_not_ge hle)
  have hint : IntervalIntegrable (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I) * Complex.I)
      volume θ₂ θ₁ := (by fun_prop : Continuous _).intervalIntegrable θ₂ θ₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => by
      have hid_c : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := by
        simpa only [id, Complex.real_smul, mul_one, one_smul] using
          (hasDerivAt_id y).smul_const (1 : ℂ)
      simpa only [one_mul] using (hid_c.mul_const Complex.I).cexp) hint
  rw [← hftc, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hnorm1 : ∀ y ∈ Set.uIoc θ₂ θ₁,
      ‖Complex.exp ((y : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := fun y _ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hnorm1
  rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)] at hb

private theorem log_sub_log_le_div' {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.log v - Real.log u ≤ (v - u) / u := by
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u v :=
    (ContinuousOn.inv₀ (continuousOn_id : ContinuousOn (fun t : ℝ => t) (Icc u v)) fun t ht =>
      (by linarith only [hu, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc huv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => Real.hasDerivAt_log
      (by rw [Set.uIcc_of_le huv] at ht; exact (by linarith only [hu, ht.1] : t ≠ 0)))
    hint
  rw [← hftc]
  have hmono := intervalIntegral.integral_mono_on huv hint
    (intervalIntegrable_const (c := u⁻¹)) fun t ht => inv_anti₀ hu ht.1
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hmono

private theorem smoothMassRealC_asymptotic (c₀ : ℝ) {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    Tendsto (fun x : ℝ =>
      smoothMassRealC c₀ σ x * ((1 - 2 * σ) * Real.log x / x ^ (1 - 2 * σ))) atTop (𝓝 1) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha : 0 < a := by linarith only [ha_def, hσ1]
  set K₀ : ℝ := (2 : ℝ) ^ (-(2 * σ)) -
    ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
    (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) + c₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmaj : Tendsto (fun x : ℝ =>
      |K₀| * a * (Real.log x / x ^ a) +
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
        (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
    have h1 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha)).const_mul (|K₀| * a)
    have h2 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos ha)).const_mul
      (1 / (a * (Real.log 2) ^ 2))
    have h3 : Tendsto (fun x : ℝ => (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (4 / a)
      rw [mul_zero] at h0
      exact h0.congr fun x => by dsimp only [Function.comp_apply]; rw [one_div]
    simpa only [mul_zero, add_zero] using (h1.add h2).add h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx4
  have hx2 : 2 ≤ x := by linarith only [hx4]
  have hx_pos : 0 < x := by linarith only [hx4]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx4])
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx_pos a
  have hsqrt_ge2 : 2 ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hx4
  have hsqrt_le : x ^ (1 / 2 : ℝ) ≤ x := by
    have h1 : 1 ≤ x := by linarith only [hx4]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  set J : ℝ := ∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2
  have hI_int : ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / (Real.log u) ^ 2) volume p q :=
    fun p q hp hpq =>
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hp, hu.1] : u ≠ 0))
        ((ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc p q)) fun u hu =>
          (by linarith only [hp, hu.1] : u ≠ 0)).pow 2)
        fun u hu => pow_ne_zero 2 (Real.log_pos
          (by linarith only [hp, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hpq
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg hx2 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hu.1]) _) (sq_nonneg _)
  have hJ_split : J = (∫ u in (2 : ℝ)..(x ^ (1 / 2 : ℝ)), u ^ (-(2 * σ)) / (Real.log u) ^ 2) +
      ∫ u in (x ^ (1 / 2 : ℝ))..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hI_int 2 (x ^ (1 / 2 : ℝ)) le_rfl hsqrt_ge2)
      (hI_int (x ^ (1 / 2 : ℝ)) x hsqrt_ge2 hsqrt_le)).symm
  have hrpow_bound : ∀ p q : ℝ, 2 ≤ p → p ≤ q → (∫ u in p..q, u ^ (a - 1)) ≤ q ^ a / a := by
    intro p q hp hpq
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume p q :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun t ht =>
        Or.inl (by linarith only [hp, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hpq
    have hderiv : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun y : ℝ => y ^ a / a) (t ^ (a - 1)) t := by
      intro t ht; rw [Set.uIcc_of_le hpq] at ht
      have ht0 : 0 < t := by linarith only [hp, ht.1]
      exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl ht0.ne')).div_const a).congr_deriv
        (mul_div_cancel_left₀ _ ha.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp_nn : 0 ≤ p ^ a / a := div_nonneg (Real.rpow_nonneg (by linarith only [hp]) a) ha.le
    linarith only [hp_nn]
  have hJ1 : (∫ u in (2 : ℝ)..(x ^ (1 / 2 : ℝ)), u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) := by
    have hrp : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume 2 (x ^ (1 / 2 : ℝ)) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hsqrt_ge2
    have hm := intervalIntegral.integral_mono_on hsqrt_ge2
      (hI_int 2 (x ^ (1 / 2 : ℝ)) le_rfl hsqrt_ge2)
      (hrp.const_mul (1 / (Real.log 2) ^ 2)) fun u hu => by
        have hlg : (Real.log 2) ^ 2 ≤ (Real.log u) ^ 2 :=
          pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two hu.1) 2
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def], one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith only [hu.1]) _)
          (pow_pos hlog2_pos 2) hlg
    rw [intervalIntegral.integral_const_mul] at hm
    have hpow_half : (x ^ (1 / 2 : ℝ)) ^ a = x ^ (a / 2) := by
      rw [← Real.rpow_mul hx_pos.le, show (1 / 2 : ℝ) * a = a / 2 by ring]
    exact hm.trans (mul_le_mul_of_nonneg_left
      ((hrpow_bound 2 (x ^ (1 / 2 : ℝ)) le_rfl hsqrt_ge2).trans_eq (by rw [hpow_half])) (by positivity))
  have hJ2 : (∫ u in (x ^ (1 / 2 : ℝ))..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (4 / (Real.log x) ^ 2) * (x ^ a / a) := by
    have hrp : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume (x ^ (1 / 2 : ℝ)) x :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith only [hsqrt_ge2, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hsqrt_le
    have hm := intervalIntegral.integral_mono_on hsqrt_le
      (hI_int (x ^ (1 / 2 : ℝ)) x hsqrt_ge2 hsqrt_le)
      (hrp.const_mul (4 / (Real.log x) ^ 2)) fun u hu => by
        have hlog_half : Real.log x / 2 ≤ Real.log u := by
          have h1 := Real.log_le_log (by linarith only [hsqrt_ge2]) hu.1
          rw [Real.log_rpow hx_pos] at h1; linarith only [h1]
        have hsq : (Real.log x) ^ 2 / 4 ≤ (Real.log u) ^ 2 := by
          have := pow_le_pow_left₀ (half_pos hlogx_pos).le hlog_half 2
          linarith only [this, show (Real.log x / 2) ^ 2 = (Real.log x) ^ 2 / 4 by ring]
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def]]
        calc u ^ (a - 1) / (Real.log u) ^ 2
            ≤ u ^ (a - 1) / ((Real.log x) ^ 2 / 4) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith only [hsqrt_ge2, hu.1]) _)
                (by positivity) hsq
          _ = (4 / (Real.log x) ^ 2) * u ^ (a - 1) := by ring
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (hrpow_bound _ x hsqrt_ge2 hsqrt_le) (by positivity))
  have hJ_le : J ≤ (1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) +
      (4 / (Real.log x) ^ 2) * (x ^ a / a) := by linarith only [hJ_split, hJ1, hJ2]
  have hid : smoothMassRealC c₀ σ x * (a * Real.log x / x ^ a) - 1 =
      K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by
    unfold smoothMassRealC
    dsimp only [K₀, J]
    rw [show 1 - 2 * σ = a by linarith only [ha_def]]
    field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne']; ring
  rw [Real.norm_eq_abs, hid]
  have hxa_half : x ^ (a / 2) / x ^ a = 1 / x ^ (a / 2) := by
    rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
      eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
  have hJ_mul : J * (Real.log x / x ^ a) ≤
      (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) + (4 / a) * (1 / Real.log x) := by
    have hm := mul_le_mul_of_nonneg_right hJ_le (div_nonneg hlogx_pos.le hxa_pos.le)
    have hrhs : ((1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) +
        (4 / (Real.log x) ^ 2) * (x ^ a / a)) * (Real.log x / x ^ a) =
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x * (x ^ (a / 2) / x ^ a)) +
          (4 / a) * (1 / Real.log x) := by
      field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne', hlog2_pos.ne']
    rw [hrhs, hxa_half, mul_one_div] at hm
    exact hm
  have hK_abs : |K₀ * (a * Real.log x / x ^ a)| = |K₀| * a * (Real.log x / x ^ a) := by
    rw [abs_mul, abs_of_pos (div_pos (mul_pos ha hlogx_pos) hxa_pos)]; ring
  have hJ_abs : |J * (Real.log x / x ^ a)| = J * (Real.log x / x ^ a) :=
    abs_of_nonneg (mul_nonneg hJ_nn (div_nonneg hlogx_pos.le hxa_pos.le))
  calc |K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a)|
      ≤ |K₀ * (a * Real.log x / x ^ a)| + |J * (Real.log x / x ^ a)| := abs_add_le _ _
    _ = |K₀| * a * (Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by rw [hK_abs, hJ_abs]
    _ ≤ |K₀| * a * (Real.log x / x ^ a) +
          (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
          (4 / a) * (1 / Real.log x) := by linarith only [hJ_mul]

private theorem renormSmooth_sub_unshifted_tendsto_zero (c₁ : ℂ) (c₀ : ℝ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (t : ℝ) (k : ℤ) :
    Tendsto (fun N : ℕ =>
      ‖renormSmoothBornCoefficient c₁ c₀ σ t k N - smoothBornCoefficient σ t k N‖) atTop (𝓝 0) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  let x : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun N => a * Real.log (x N) / (x N) ^ a
  have hsc_zero : Tendsto sc atTop (𝓝 0) := by
    have h0 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha0)).const_mul a
    rw [mul_zero] at h0
    exact (h0.comp hx_top).congr fun N => by dsimp only [Function.comp_apply, sc]; ring
  have hH0 := (smoothMassRealC_asymptotic 0 hσ0 hσ1).comp hx_top
  have hHc := (smoothMassRealC_asymptotic c₀ hσ0 hσ1).comp hx_top
  have hBsm_bdd : ∀ᶠ N : ℕ in atTop, ‖smoothBornCoefficient σ t k N‖ ≤ 2 := by
    have hd0 : Tendsto (fun n : ℕ =>
        ‖bornCoefficient σ t k n - smoothBornCoefficient σ t k n‖) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul] using
        subcritical_bornCoefficient_sub_smooth_superPolyLog hσ0 hσ1 t k 0
    have hbc_lim := subcritical_norm_bornCoefficient_tendsto hσ0 hσ1 t k
    have hlor_le1 : bornLorentzianLimit σ t k ≤ 1 := by
      rw [bornLorentzianLimit]
      have hsq : (1 - 2 * σ) ^ 2 ≤ (1 - 2 * σ) ^ 2 + ((k : ℝ) * t) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hrt : 1 - 2 * σ ≤ Real.sqrt ((1 - 2 * σ) ^ 2 + ((k : ℝ) * t) ^ 2) := by
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq ha0.le] at h1
      exact div_le_one_of_le₀ hrt (Real.sqrt_nonneg _)
    filter_upwards [hd0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hbc_lim.eventually (gt_mem_nhds (by linarith only [hlor_le1] : bornLorentzianLimit σ t k < 3 / 2))]
      with N h1 h2
    have htri := norm_sub_le (smoothBornCoefficient σ t k N) (bornCoefficient σ t k N)
    rw [norm_sub_rev] at htri
    have hsum := norm_add_le (bornCoefficient σ t k N)
      (smoothBornCoefficient σ t k N - bornCoefficient σ t k N)
    rw [add_sub_cancel] at hsum
    rw [norm_sub_rev] at h1
    linarith only [hsum, h1, h2]
  have hmaj : Tendsto (fun N : ℕ => 2 * (‖c₁‖ + 2 * |c₀|) * sc N) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsc_zero.const_mul (2 * (‖c₁‖ + 2 * |c₀|))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
  filter_upwards [hH0.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hHc.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hBsm_bdd, eventually_ge_atTop 1] with N h0_lo hc_lo hB2 _
  dsimp only [Function.comp_apply] at h0_lo hc_lo
  have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
  have hx1 : 1 < x N := by dsimp only [x]; exact_mod_cast (by omega : 1 < N + 2)
  have hsc_pos : 0 < sc N :=
    div_pos (mul_pos ha0 (Real.log_pos hx1)) (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) a)
  have hH0_pos : 0 < smoothMassRealC 0 σ (x N) := by
    have := (div_le_iff₀ hsc_pos).mpr h0_lo
    exact lt_of_lt_of_le (div_pos (by norm_num) hsc_pos) this
  have hHc_ge : 1 / (2 * sc N) ≤ smoothMassRealC c₀ σ (x N) := by
    have h1 := (div_le_iff₀ hsc_pos).mpr hc_lo
    refine le_trans (le_of_eq ?_) h1
    field_simp [hsc_pos.ne']
  have hHc_pos : 0 < smoothMassRealC c₀ σ (x N) :=
    lt_of_lt_of_le (div_pos zero_lt_one (by positivity)) hHc_ge
  set s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I
  set U₀ : ℂ := smoothPrimeSum s (x N)
  set H₀c : ℂ := (smoothMassRealC 0 σ (x N) : ℂ)
  set Hcc : ℂ := (smoothMassRealC c₀ σ (x N) : ℂ)
  have hH0_eq : smoothPrimeSum ((2 * σ : ℝ) : ℂ) (x N) = H₀c := by
    have h := ofReal_smoothMassRealC 0 hσ1 hx2
    simpa only [Complex.ofReal_zero, add_zero] using h.symm
  have hHc_eq : smoothPrimeSum ((2 * σ : ℝ) : ℂ) (x N) + (c₀ : ℂ) = Hcc :=
    (ofReal_smoothMassRealC c₀ hσ1 hx2).symm
  have hH0_ne : H₀c ≠ 0 := Complex.ofReal_ne_zero.mpr hH0_pos.ne'
  have hHc_ne : Hcc ≠ 0 := Complex.ofReal_ne_zero.mpr hHc_pos.ne'
  have hrel : Hcc = H₀c + (c₀ : ℂ) := by rw [← hHc_eq, hH0_eq]
  have hH0c_ne : H₀c + (c₀ : ℂ) ≠ 0 := by rwa [← hrel]
  have hquot_id : renormSmoothBornCoefficient c₁ c₀ σ t k N - smoothBornCoefficient σ t k N =
      (c₁ - (c₀ : ℂ) * smoothBornCoefficient σ t k N) / Hcc := by
    rw [renormSmoothBornCoefficient, smoothBornCoefficient]
    change (U₀ + c₁) / (smoothPrimeSum ((2 * σ : ℝ) : ℂ) (x N) + (c₀ : ℂ)) -
        U₀ / smoothPrimeSum ((2 * σ : ℝ) : ℂ) (x N) =
      (c₁ - (c₀ : ℂ) * (U₀ / smoothPrimeSum ((2 * σ : ℝ) : ℂ) (x N))) / Hcc
    rw [hH0_eq, hrel]
    field_simp [hH0_ne, hH0c_ne]; ring
  rw [hquot_id, norm_div, Complex.norm_real, Real.norm_of_nonneg hHc_pos.le]
  have hnum_le : ‖c₁ - (c₀ : ℂ) * smoothBornCoefficient σ t k N‖ ≤ ‖c₁‖ + 2 * |c₀| := by
    calc ‖c₁ - (c₀ : ℂ) * smoothBornCoefficient σ t k N‖
        ≤ ‖c₁‖ + ‖(c₀ : ℂ) * smoothBornCoefficient σ t k N‖ := norm_sub_le _ _
      _ = ‖c₁‖ + |c₀| * ‖smoothBornCoefficient σ t k N‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖c₁‖ + |c₀| * 2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hB2 (abs_nonneg c₀))
      _ = ‖c₁‖ + 2 * |c₀| := by ring
  calc ‖c₁ - (c₀ : ℂ) * smoothBornCoefficient σ t k N‖ / smoothMassRealC c₀ σ (x N)
      ≤ (‖c₁‖ + 2 * |c₀|) / (1 / (2 * sc N)) :=
        div_le_div_of_le_of_le' (by positivity) hnum_le
          (div_pos zero_lt_one (by positivity)) hHc_ge
    _ = 2 * (‖c₁‖ + 2 * |c₀|) * sc N := by field_simp [hsc_pos.ne']

private theorem renorm_smooth_born_step_bounds (c₁ : ℂ) (c₀ : ℝ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    ∃ (N_s : ℕ) (δ C_s : ℝ), 4 ≤ N_s ∧ 0 < δ ∧ 0 < C_s ∧
      ∀ n : ℕ, N_s ≤ n →
        let xn : ℝ := ((n + 2 : ℕ) : ℝ)
        let xn1 : ℝ := ((n + 3 : ℕ) : ℝ)
        0 < smoothMassRealC c₀ σ xn ∧
        0 < bornMass σ n ∧
        xn ^ (1 - 2 * σ) / (2 * (1 - 2 * σ) * Real.log xn) ≤ smoothMassRealC c₀ σ xn ∧
        smoothMassRealC c₀ σ xn ≤ 2 * xn ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log xn) ∧
        xn ^ (1 - 2 * σ) / (2 * (1 - 2 * σ) * Real.log xn) ≤ bornMass σ n ∧
        ‖renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖ ≤ 1 - δ ∧
        ‖bornCoefficient σ t k₀ n‖ ≤ 1 - δ ∧
        0 ≤ 1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 ∧
        1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 ≤ C_s / xn ∧
        ‖((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ) -
            (renormSmoothBornCoefficient c₁ c₀ σ t k₀ (n + 1) -
                renormSmoothBornCoefficient c₁ c₀ σ t k₀ n) /
              ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n)‖ ≤
          C_s / xn ^ 2 ∧
        ‖((phase t (n + 4) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁ c₀ σ t k₀ (n + 1))⁻¹ -
            ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n)⁻¹‖ ≤
          C_s / xn := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  set ω : ℝ := (k₀ : ℝ) * t with hω_def
  have hω_ne : ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk₀) ht
  have hlor_lt1 : bornLorentzianLimit σ t k₀ < 1 := by
    rw [bornLorentzianLimit, ← ha_def, ← hω_def]
    have hsq_gt : a ^ 2 < a ^ 2 + ω ^ 2 := lt_add_of_pos_right _ (sq_pos_of_ne_zero hω_ne)
    have hsqrt_gt : a < Real.sqrt (a ^ 2 + ω ^ 2) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg a) hsq_gt
      rwa [Real.sqrt_sq ha0.le] at h1
    exact (div_lt_one (lt_trans ha0 hsqrt_gt)).mpr hsqrt_gt
  set δ : ℝ := (1 - bornLorentzianLimit σ t k₀) / 2 with hδ_def
  have hδ_pos : 0 < δ := by linarith only [hδ_def, hlor_lt1]
  have h1_sub_δ : bornLorentzianLimit σ t k₀ < 1 - δ := by linarith only [hδ_def, hlor_lt1]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hbc_lim := subcritical_norm_bornCoefficient_tendsto hσ0 hσ1 t k₀
  have hren_lim : Tendsto (fun n : ℕ => ‖renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖) atTop
      (𝓝 (bornLorentzianLimit σ t k₀)) := by
    have hd1 : Tendsto (fun n : ℕ =>
        ‖bornCoefficient σ t k₀ n - smoothBornCoefficient σ t k₀ n‖) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul] using
        subcritical_bornCoefficient_sub_smooth_superPolyLog hσ0 hσ1 t k₀ 0
    have hd2 := renormSmooth_sub_unshifted_tendsto_zero c₁ c₀ hσ0 hσ1 t k₀
    have hmaj0 : Tendsto (fun n : ℕ =>
        ‖bornCoefficient σ t k₀ n - smoothBornCoefficient σ t k₀ n‖ +
          ‖renormSmoothBornCoefficient c₁ c₀ σ t k₀ n - smoothBornCoefficient σ t k₀ n‖)
        atTop (𝓝 0) := by
      simpa only [add_zero] using hd1.add hd2
    have hdiff_zero : Tendsto (fun n : ℕ =>
        ‖bornCoefficient σ t k₀ n‖ - ‖renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hmaj0
      rw [Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have h := norm_add_le (bornCoefficient σ t k₀ n - smoothBornCoefficient σ t k₀ n)
        (smoothBornCoefficient σ t k₀ n - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n)
      rw [sub_add_sub_cancel, norm_sub_rev (smoothBornCoefficient σ t k₀ n)] at h
      exact h
    have hsub := hbc_lim.sub hdiff_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun n => sub_sub_cancel _ _
  have hH_asymp := (smoothMassRealC_asymptotic c₀ hσ0 hσ1).comp hx_top
  have hM_asymp : Tendsto (fun n : ℕ =>
      bornMass σ n * (a * Real.log (xseq n) / (xseq n) ^ a)) atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, xseq]
    have hcut : cutoff ((n + 2 : ℕ) : ℝ) = n := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, mul_div_assoc]
    have hsum_eq : (∑ p ∈ primes n, (p : ℝ) ^ (a - 1)) = ∑ p ∈ primes n, bornWeight σ p :=
      Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    rw [hsum_eq]
  have hev_base : ∀ᶠ n : ℕ in atTop,
      1 / 2 ≤ smoothMassRealC c₀ σ (xseq n) * (a * Real.log (xseq n) / (xseq n) ^ a) ∧
      smoothMassRealC c₀ σ (xseq n) * (a * Real.log (xseq n) / (xseq n) ^ a) ≤ 2 ∧
      1 / 2 ≤ bornMass σ n * (a * Real.log (xseq n) / (xseq n) ^ a) ∧
      ‖renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖ ≤ 1 - δ ∧
      ‖bornCoefficient σ t k₀ n‖ ≤ 1 - δ := by
    filter_upwards [
      hH_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hM_asymp.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hren_lim.eventually (Iic_mem_nhds h1_sub_δ),
      hbc_lim.eventually (Iic_mem_nhds h1_sub_δ)] with n hn1 hn2 hn3 hn4
    exact ⟨hn1.1, hn1.2, hn2, hn3, hn4⟩
  have hev_succ : ∀ᶠ n : ℕ in atTop,
      1 / 2 ≤ smoothMassRealC c₀ σ (xseq (n + 1)) * (a * Real.log (xseq (n + 1)) / (xseq (n + 1)) ^ a) ∧
      ‖renormSmoothBornCoefficient c₁ c₀ σ t k₀ (n + 1)‖ ≤ 1 - δ := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hev_base] with n hn
    exact ⟨hn.1, hn.2.2.2.1⟩
  rw [Filter.eventually_atTop] at hev_base hev_succ
  obtain ⟨N₁, hN₁⟩ := hev_base
  obtain ⟨N₂, hN₂⟩ := hev_succ
  set N_s : ℕ := max 4 (max N₁ N₂)
  set C_rot : ℝ := 2 * a * |ω| / δ
  set C_bdiff : ℝ := 2 * (2 * a + C_rot)
  set C_s : ℝ := 1 + 2 * a + C_rot + (|ω| + C_bdiff) / δ ^ 2
  refine ⟨N_s, δ, C_s, le_max_left _ _, hδ_pos, by dsimp only [C_s, C_bdiff, C_rot]; positivity, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 4 _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 4 _)) hn
  obtain ⟨hH_lo, hH_hi, hM_lo, hBsm_n, hB_n⟩ := hN₁ n hn1
  obtain ⟨_, hBsm_n1⟩ := hN₂ n hn2
  dsimp only
  set xn : ℝ := ((n + 2 : ℕ) : ℝ)
  set xn1 : ℝ := ((n + 3 : ℕ) : ℝ)
  change 1 / 2 ≤ smoothMassRealC c₀ σ xn * (a * Real.log xn / xn ^ a) at hH_lo
  change smoothMassRealC c₀ σ xn * (a * Real.log xn / xn ^ a) ≤ 2 at hH_hi
  change 1 / 2 ≤ bornMass σ n * (a * Real.log xn / xn ^ a) at hM_lo
  have hxn_ge6 : (6 : ℝ) ≤ xn := by
    have hn4 : 4 ≤ n := le_trans (le_max_left 4 _) hn
    dsimp only [xn]; exact_mod_cast (by omega : 6 ≤ n + 2)
  have hxn_pos : 0 < xn := by linarith only [hxn_ge6]
  have hxn2 : 2 ≤ xn := by linarith only [hxn_ge6]
  have hxn1_eq_add : xn1 = xn + 1 := by dsimp only [xn, xn1]; push_cast; ring
  have hxn_le1 : xn ≤ xn1 := by linarith only [hxn1_eq_add]
  have hxn1_2 : 2 ≤ xn1 := hxn2.trans hxn_le1
  have hlog_pos : 0 < Real.log xn := Real.log_pos (by linarith only [hxn_ge6])
  have hxa_pos : 0 < xn ^ a := Real.rpow_pos_of_pos hxn_pos a
  have hsc_pos : 0 < a * Real.log xn / xn ^ a := div_pos (mul_pos ha0 hlog_pos) hxa_pos
  have hH_low_b : xn ^ a / (2 * a * Real.log xn) ≤ smoothMassRealC c₀ σ xn := by
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc_pos).mpr hH_lo)
    field_simp [ha0.ne', hlog_pos.ne', hxa_pos.ne']
  have hH_high_b : smoothMassRealC c₀ σ xn ≤ 2 * xn ^ a / (a * Real.log xn) := by
    refine ((le_div_iff₀ hsc_pos).mpr hH_hi).trans (le_of_eq ?_)
    field_simp [ha0.ne', hlog_pos.ne', hxa_pos.ne']
  have hM_low_b : xn ^ a / (2 * a * Real.log xn) ≤ bornMass σ n := by
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc_pos).mpr hM_lo)
    field_simp [ha0.ne', hlog_pos.ne', hxa_pos.ne']
  have hH_pos : 0 < smoothMassRealC c₀ σ xn := lt_of_lt_of_le (div_pos hxa_pos (by positivity)) hH_low_b
  have hM_pos : 0 < bornMass σ n := lt_of_lt_of_le (div_pos hxa_pos (by positivity)) hM_low_b
  have hΔH_eq := smoothMassRealC_sub_eq_integral c₀ hσ1 hxn2 hxn_le1
  have hcont_H : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume xn xn1 :=
    (ContinuousOn.div
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith only [hxn2, hu.1] : u ≠ 0))
      (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc xn xn1)) fun u hu =>
        (by linarith only [hxn2, hu.1] : u ≠ 0))
      fun u hu => (Real.log_pos (by linarith only [hxn_ge6, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hxn_le1
  have hΔH_nn : 0 ≤ smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn := by
    rw [hΔH_eq]
    exact intervalIntegral.integral_nonneg hxn_le1 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hxn2, hu.1]) _)
        (Real.log_pos (by linarith only [hxn_ge6, hu.1])).le
  have hH1_ge : smoothMassRealC c₀ σ xn ≤ smoothMassRealC c₀ σ xn1 := by linarith only [hΔH_nn]
  have hH1_pos : 0 < smoothMassRealC c₀ σ xn1 := lt_of_lt_of_le hH_pos hH1_ge
  have hΔH_le : smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn ≤ xn ^ (-(2 * σ)) / Real.log xn := by
    rw [hΔH_eq]
    have hm := intervalIntegral.integral_mono_on hxn_le1 hcont_H
      (intervalIntegrable_const (c := xn ^ (-(2 * σ)) / Real.log xn)) fun u hu =>
        div_le_div_of_le_of_le' (Real.rpow_nonneg hxn_pos.le _)
          (Real.rpow_le_rpow_of_nonpos hxn_pos hu.1 (by linarith only [hσ0]))
          hlog_pos (Real.log_le_log hxn_pos hu.1)
    rw [intervalIntegral.integral_const, show xn1 - xn = 1 by linarith only [hxn1_eq_add], one_smul] at hm
    exact hm
  have hu_sm_nn : 0 ≤ 1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 := by
    rw [sub_nonneg]; exact (div_le_one hH1_pos).mpr hH1_ge
  have hu_sm_eq : 1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 =
      (smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn) / smoothMassRealC c₀ σ xn1 := by
    field_simp [hH1_pos.ne']
  have hu_sm_le_2a : 1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 ≤ 2 * a / xn := by
    rw [hu_sm_eq]
    have h1 : (smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn) / smoothMassRealC c₀ σ xn1 ≤
        (xn ^ (-(2 * σ)) / Real.log xn) / (xn ^ a / (2 * a * Real.log xn)) :=
      div_le_div_of_le_of_le' (div_nonneg (Real.rpow_nonneg hxn_pos.le _) hlog_pos.le)
        hΔH_le (div_pos hxa_pos (by positivity)) (hH_low_b.trans hH1_ge)
    refine h1.trans (le_of_eq ?_)
    have hxa_split : xn ^ a = xn ^ (-(2 * σ)) * xn := by
      rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hxn_pos, Real.rpow_one]
    rw [hxa_split]
    have hrp_ne : xn ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hxn_pos _).ne'
    field_simp [hrp_ne, hlog_pos.ne', hxn_pos.ne', ha0.ne']
  have hu_sm_le : 1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 ≤ C_s / xn :=
    hu_sm_le_2a.trans (div_le_div_of_nonneg_right
      (by dsimp only [C_s]; linarith only [(by positivity : 0 ≤ C_rot),
        (by positivity : 0 ≤ (|ω| + C_bdiff) / δ ^ 2)]) hxn_pos.le)
  set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
  set z₄ : ℂ := (phase t (n + 4) : ℂ) ^ (-k₀)
  have hz3_norm : ‖z₃‖ = 1 := by dsimp only [z₃]; rw [norm_zpow, Circle.norm_coe, one_zpow]
  have hz4_norm : ‖z₄‖ = 1 := by dsimp only [z₄]; rw [norm_zpow, Circle.norm_coe, one_zpow]
  have hph_exp : ∀ q : ℕ, (phase t q : ℂ) ^ (-k₀) =
      Complex.exp (((ω * Real.log (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro q
    rw [phase, ← Circle.coe_zpow, ← Circle.exp_intCast_mul, Circle.coe_exp]
    congr 2; rw [hω_def, Int.cast_neg]; ring
  set B₀ : ℂ := renormSmoothBornCoefficient c₁ c₀ σ t k₀ n
  set B₁ : ℂ := renormSmoothBornCoefficient c₁ c₀ σ t k₀ (n + 1)
  have hden0_ge : δ ≤ ‖z₃ - B₀‖ := by
    have h := norm_sub_norm_le z₃ B₀; rw [hz3_norm] at h; linarith only [h, hBsm_n]
  have hden1_ge : δ ≤ ‖z₄ - B₁‖ := by
    have h := norm_sub_norm_le z₄ B₁; rw [hz4_norm] at h; linarith only [h, hBsm_n1]
  have hden0_ne : z₃ - B₀ ≠ 0 := fun h => by
    rw [h, norm_zero] at hden0_ge; linarith only [hδ_pos, hden0_ge]
  have hden1_ne : z₄ - B₁ ≠ 0 := fun h => by
    rw [h, norm_zero] at hden1_ge; linarith only [hδ_pos, hden1_ge]
  set s : ℂ := ((2 * σ : ℝ) : ℂ) - ((ω : ℝ) : ℂ) * Complex.I
  have hs_ne1 : s ≠ 1 := fun h => by
    have hr := congrArg Complex.re h
    simp only [s, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.one_re] at hr
    linarith only [hr, hσ1]
  set U₀ : ℂ := smoothPrimeSum s xn + c₁
  set U₁ : ℂ := smoothPrimeSum s xn1 + c₁
  have hB0_eq : B₀ = U₀ / (smoothMassRealC c₀ σ xn : ℂ) := by
    dsimp only [B₀, renormSmoothBornCoefficient, U₀, s, ω, xn]
    rw [← ofReal_smoothMassRealC c₀ hσ1 hxn2]
  have hB1_eq : B₁ = U₁ / (smoothMassRealC c₀ σ xn1 : ℂ) := by
    dsimp only [B₁, renormSmoothBornCoefficient, U₁, s, ω]
    have hcast : ((n + 1 + 2 : ℕ) : ℝ) = xn1 := rfl
    rw [hcast, ← ofReal_smoothMassRealC c₀ hσ1 hxn1_2]
  have halg_sm : ((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ) -
      (B₁ - B₀) / (z₃ - B₀) =
      (((smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn : ℝ) : ℂ) * z₃ - (U₁ - U₀)) /
        ((smoothMassRealC c₀ σ xn1 : ℂ) * (z₃ - B₀)) := by
    have hH0_c : (smoothMassRealC c₀ σ xn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH_pos.ne'
    have hH1_c : (smoothMassRealC c₀ σ xn1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH1_pos.ne'
    have h1_c : ((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ) =
        1 - (smoothMassRealC c₀ σ xn : ℂ) / (smoothMassRealC c₀ σ xn1 : ℂ) := by push_cast; ring
    rw [h1_c, hB0_eq, hB1_eq, Complex.ofReal_sub]
    set h0c : ℂ := (smoothMassRealC c₀ σ xn : ℂ)
    set h1c : ℂ := (smoothMassRealC c₀ σ xn1 : ℂ)
    have hdz : h0c * z₃ - U₀ ≠ 0 := by
      intro hz; apply hden0_ne; rw [hB0_eq]; field_simp [hH0_c]; linear_combination hz
    field_simp [hH0_c, hH1_c, hden0_ne, hdz]; ring
  have hrot_num : ‖((smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn : ℝ) : ℂ) * z₃ - (U₁ - U₀)‖ ≤
      (|ω| / xn) * (smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn) := by
    have hU_sub : U₁ - U₀ = ∫ u in xn..xn1, (u : ℂ) ^ (-s) / (Real.log u : ℂ) := by
      dsimp only [U₀, U₁]
      rw [add_sub_add_right_eq_sub]
      exact smoothPrimeSum_sub_eq_integral' hs_ne1 hxn2 hxn_le1
    have hH_sub_c : ((smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn : ℝ) : ℂ) * z₃ =
        ∫ u in xn..xn1, ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) * z₃ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, ← hΔH_eq]
    have hI_lhs : IntervalIntegrable
        (fun u : ℝ => ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) * z₃) volume xn xn1 := by
      have hc_real : ContinuousOn (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) (Icc xn xn1) :=
        ContinuousOn.div
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hxn2, hu.1] : u ≠ 0))
          (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc xn xn1)) fun u hu =>
            (by linarith only [hxn2, hu.1] : u ≠ 0))
          fun u hu => (Real.log_pos (by linarith only [hxn_ge6, hu.1] : (1 : ℝ) < u)).ne'
      exact ((Complex.continuous_ofReal.comp_continuousOn hc_real).mul
        continuousOn_const).intervalIntegrable_of_Icc hxn_le1
    have hI_rhs : IntervalIntegrable
        (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume xn xn1 :=
      (_root_.RHTower.continuousOn_cpow_div_log.mono
        (Set.Icc_subset_Icc hxn2 le_rfl)).intervalIntegrable_of_Icc hxn_le1
    rw [hH_sub_c, hU_sub, ← intervalIntegral.integral_sub hI_lhs hI_rhs]
    refine (intervalIntegral.norm_integral_le_integral_norm hxn_le1).trans ?_
    have hm := intervalIntegral.integral_mono_on hxn_le1 (hI_lhs.sub hI_rhs).norm
      (hcont_H.const_mul (|ω| / xn)) fun u hu => by
        have hu_pos : 0 < u := by linarith only [hxn_ge6, hu.1]
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
        have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith only [hxn_ge6, hu.1])
        have hcpow_s : (u : ℂ) ^ (-s) / (Real.log u : ℂ) =
            ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) *
              Complex.exp (((ω * Real.log u : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu_pos.le,
            show (Real.log u : ℂ) * (-s) =
              ((-(2 * σ) * Real.log u : ℝ) : ℂ) + ((ω * Real.log u : ℝ) : ℂ) * Complex.I by
              dsimp only [s]; push_cast; ring,
            Complex.exp_add, ← Complex.ofReal_exp, mul_comm (-(2 * σ)) (Real.log u),
            ← Real.rpow_def_of_pos hu_pos, Complex.ofReal_div, div_mul_eq_mul_div]
        have hz3_exp : z₃ = Complex.exp (((ω * Real.log xn1 : ℝ) : ℂ) * Complex.I) := hph_exp (n + 3)
        rw [hcpow_s, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu_pos.le _) hlogu_pos.le), hz3_exp]
        have hexp_b := norm_exp_I_sub_le' (ω * Real.log xn1) (ω * Real.log u)
        rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu_pos hu.2))] at hexp_b
        have hlg_b : Real.log xn1 - Real.log u ≤ 1 / xn :=
          (log_sub_log_le_div' hu_pos hu.2).trans
            ((div_le_div_of_nonneg_right (by linarith only [hxn1_eq_add, hu.1]) hu_pos.le).trans
              (one_div_le_one_div_of_le hxn_pos hu.1))
        have hprod : |ω| * (Real.log xn1 - Real.log u) ≤ |ω| / xn := by
          have := mul_le_mul_of_nonneg_left hlg_b (abs_nonneg ω); rwa [mul_one_div] at this
        have hfin := mul_le_mul_of_nonneg_left (hexp_b.trans hprod)
          (div_nonneg (Real.rpow_nonneg hu_pos.le (-(2 * σ))) hlogu_pos.le)
        linarith only [hfin, show (u ^ (-(2 * σ)) / Real.log u) * (|ω| / xn) =
          (|ω| / xn) * (u ^ (-(2 * σ)) / Real.log u) by ring]
    rw [intervalIntegral.integral_const_mul, ← hΔH_eq] at hm
    exact hm
  have hrot_step : ‖((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ) -
      (B₁ - B₀) / (z₃ - B₀)‖ ≤ C_rot / xn ^ 2 := by
    rw [halg_sm, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH1_pos.le]
    have hden_ge : smoothMassRealC c₀ σ xn1 * δ ≤ smoothMassRealC c₀ σ xn1 * ‖z₃ - B₀‖ :=
      mul_le_mul_of_nonneg_left hden0_ge hH1_pos.le
    have h1 : ‖((smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn : ℝ) : ℂ) * z₃ - (U₁ - U₀)‖ /
        (smoothMassRealC c₀ σ xn1 * ‖z₃ - B₀‖) ≤
        ((|ω| / xn) * (smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn)) /
          (smoothMassRealC c₀ σ xn1 * δ) :=
      div_le_div_of_le_of_le' (mul_nonneg (by positivity) hΔH_nn) hrot_num
        (mul_pos hH1_pos hδ_pos) hden_ge
    have h2 : ((|ω| / xn) * (smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn)) /
        (smoothMassRealC c₀ σ xn1 * δ) =
        (|ω| / (δ * xn)) * (1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1) := by
      rw [hu_sm_eq]; field_simp [hH1_pos.ne', hδ_pos.ne', hxn_pos.ne']
    rw [h2] at h1
    calc ‖((smoothMassRealC c₀ σ xn1 - smoothMassRealC c₀ σ xn : ℝ) : ℂ) * z₃ - (U₁ - U₀)‖ /
            (smoothMassRealC c₀ σ xn1 * ‖z₃ - B₀‖)
        ≤ (|ω| / (δ * xn)) * (2 * a / xn) :=
          h1.trans (mul_le_mul_of_nonneg_left hu_sm_le_2a (by positivity))
      _ = C_rot / xn ^ 2 := by dsimp only [C_rot]; field_simp [hδ_pos.ne', hxn_pos.ne']
  have hrot_step_Cs : ‖((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ) -
      (B₁ - B₀) / (z₃ - B₀)‖ ≤ C_s / xn ^ 2 :=
    hrot_step.trans (div_le_div_of_nonneg_right
      (by dsimp only [C_s]; linarith only [ha0, (by positivity : 0 ≤ (|ω| + C_bdiff) / δ ^ 2)])
      (sq_nonneg xn))
  have hB_diff_le : ‖B₁ - B₀‖ ≤ C_bdiff / xn := by
    have hq_norm : ‖(B₁ - B₀) / (z₃ - B₀)‖ ≤ (2 * a + C_rot) / xn := by
      have htri : ‖(B₁ - B₀) / (z₃ - B₀)‖ ≤
          ‖((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ)‖ +
            ‖((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ) -
              (B₁ - B₀) / (z₃ - B₀)‖ := by
        have := norm_sub_le ((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ)
          (((1 - smoothMassRealC c₀ σ xn / smoothMassRealC c₀ σ xn1 : ℝ) : ℂ) - (B₁ - B₀) / (z₃ - B₀))
        rwa [sub_sub_cancel] at this
      rw [Complex.norm_real, Real.norm_of_nonneg hu_sm_nn] at htri
      have hsq_le : C_rot / xn ^ 2 ≤ C_rot / xn :=
        div_le_div_of_nonneg_left (by dsimp only [C_rot]; positivity) hxn_pos (by nlinarith only [hxn_ge6])
      calc ‖(B₁ - B₀) / (z₃ - B₀)‖
          ≤ 2 * a / xn + C_rot / xn := by linarith only [htri, hu_sm_le_2a, hrot_step, hsq_le]
        _ = (2 * a + C_rot) / xn := by ring
    have hden0_le2 : ‖z₃ - B₀‖ ≤ 2 := by
      have h := norm_sub_le z₃ B₀; rw [hz3_norm] at h; linarith only [h, hBsm_n, hδ_pos]
    rw [show ‖B₁ - B₀‖ = ‖(B₁ - B₀) / (z₃ - B₀)‖ * ‖z₃ - B₀‖ by
      rw [← norm_mul, div_mul_cancel₀ _ hden0_ne]]
    calc ‖(B₁ - B₀) / (z₃ - B₀)‖ * ‖z₃ - B₀‖
        ≤ ((2 * a + C_rot) / xn) * 2 :=
          mul_le_mul hq_norm hden0_le2 (norm_nonneg _) (by dsimp only [C_rot]; positivity)
      _ = C_bdiff / xn := by dsimp only [C_bdiff]; ring
  have hz_diff_le : ‖z₃ - z₄‖ ≤ |ω| / xn := by
    dsimp only [z₃, z₄]
    rw [hph_exp (n + 3), hph_exp (n + 4)]
    have hb := norm_exp_I_sub_le' (ω * Real.log ((n + 3 : ℕ) : ℝ)) (ω * Real.log ((n + 4 : ℕ) : ℝ))
    have h34_le : ((n + 3 : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ n + 4)
    have h3_pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h3_pos h34_le))] at hb
    have hlg := log_sub_log_le_div' h3_pos h34_le
    rw [show ((n + 4 : ℕ) : ℝ) - ((n + 3 : ℕ) : ℝ) = 1 by push_cast; ring] at hlg
    have h1_le : 1 / ((n + 3 : ℕ) : ℝ) ≤ 1 / xn :=
      one_div_le_one_div_of_le hxn_pos (by dsimp only [xn]; exact_mod_cast (by omega : n + 2 ≤ n + 3))
    have hm := mul_le_mul_of_nonneg_left (hlg.trans h1_le) (abs_nonneg ω)
    rw [mul_one_div] at hm
    exact hb.trans hm
  have hinv_diff : ‖(z₄ - B₁)⁻¹ - (z₃ - B₀)⁻¹‖ ≤ C_s / xn := by
    have halg_inv : (z₄ - B₁)⁻¹ - (z₃ - B₀)⁻¹ =
        ((z₃ - z₄) + (B₁ - B₀)) / ((z₄ - B₁) * (z₃ - B₀)) := by
      field_simp [hden0_ne, hden1_ne]; ring
    rw [halg_inv, norm_div, norm_mul]
    have hden_prod : δ ^ 2 ≤ ‖z₄ - B₁‖ * ‖z₃ - B₀‖ := by
      rw [sq]; exact mul_le_mul hden1_ge hden0_ge hδ_pos.le (norm_nonneg _)
    have hnum_le : ‖(z₃ - z₄) + (B₁ - B₀)‖ ≤ (|ω| + C_bdiff) / xn :=
      (norm_add_le _ _).trans ((add_le_add hz_diff_le hB_diff_le).trans_eq (by ring))
    have hq : ‖(z₃ - z₄) + (B₁ - B₀)‖ / (‖z₄ - B₁‖ * ‖z₃ - B₀‖) ≤
        (((|ω| + C_bdiff) / δ ^ 2)) / xn :=
      (div_le_div_of_le_of_le' (by dsimp only [C_bdiff, C_rot]; positivity) hnum_le
        (pow_pos hδ_pos 2) hden_prod).trans_eq (by ring)
    exact hq.trans (div_le_div_of_nonneg_right
      (by dsimp only [C_s]; linarith only [ha0, (by dsimp only [C_rot]; positivity : 0 ≤ C_rot)])
      hxn_pos.le)
  exact ⟨hH_pos, hM_pos, hH_low_b, hH_high_b, hM_low_b, hBsm_n, hB_n,
    hu_sm_nn, hu_sm_le, hrot_step_Cs, hinv_diff⟩

private theorem renorm_smoothMass_sub_bornMass_bound_of_mode_error (c₁ : ℂ) (c₀ : ℝ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α β : ℝ} (_hα0 : 0 < α) (hβ0 : 0 < β) (hβα : β < α) (hβ_half : β < 1 / 2)
    {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (herr : ∀ n : ℕ, N₀ ≤ n →
      ‖bornCoefficient σ t k₀ n - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖ ≤
        c * ((n + 2 : ℕ) : ℝ) ^ (-α)) :
    ∃ (M₂ : ℕ) (C_HM : ℝ), 0 < C_HM ∧
      ∀ m : ℕ, M₂ ≤ m →
        |smoothMassRealC c₀ σ ((m + 2 : ℕ) : ℝ) - bornMass σ m| ≤
          C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β) / Real.log ((m + 2 : ℕ) : ℝ) := by
  obtain ⟨N_s, δ, C_s, hNs4, hδ_pos, hCs_pos, hstep⟩ :=
    renorm_smooth_born_step_bounds c₁ c₀ hσ0 hσ1 ht hk₀
  have hdisc_step : ∀ n : ℕ, 3 ≤ n →
      ((1 - bornMass σ n / bornMass σ (n + 1) : ℝ) : ℂ) =
        (bornCoefficient σ t k₀ (n + 1) - bornCoefficient σ t k₀ n) /
          ((phase t (n + 3) : ℂ) ^ (-k₀) - bornCoefficient σ t k₀ n) ∧
      0 ≤ 1 - bornMass σ n / bornMass σ (n + 1) ∧
      1 - bornMass σ n / bornMass σ (n + 1) ≤
        ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) / bornMass σ (n + 1) := by
    intro n hn3
    obtain ⟨hstep_if, h1_sub_re, _⟩ := bornStepExtraction_eq_and_prime_iff σ ht hk₀ (j := n) hn3
    have hre_eq : 1 - bornMass σ n / bornMass σ (n + 1) = (bornStepExtraction σ t k₀ n).re := by
      linarith only [h1_sub_re]
    have hbm1_pos : 0 < bornMass σ (n + 1) := by
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have hc_eq : ((1 - bornMass σ n / bornMass σ (n + 1) : ℝ) : ℂ) = bornStepExtraction σ t k₀ n := by
      rw [hre_eq, hstep_if]; split_ifs <;> simp
    refine ⟨hc_eq, ?_, ?_⟩
    · rw [hre_eq, hstep_if]; split_ifs
      · rw [Complex.ofReal_re]
        exact div_nonneg (Real.rpow_nonneg (by positivity) _) hbm1_pos.le
      · simp
    · rw [hre_eq, hstep_if]; split_ifs
      · rw [Complex.ofReal_re, bornWeight]
      · rw [Complex.zero_re]; exact div_nonneg (Real.rpow_nonneg (by positivity) _) hbm1_pos.le
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have h1_sub_β : 0 < 1 - β := by linarith only [hβ_half]
  have hα_sub_β : 0 < α - β := by linarith only [hβα]
  have hev_decay : ∀ᶠ n : ℕ in atTop,
      2 * a * (Real.log (xseq n) / xseq n) ≤ 1 / 2 ∧
      C_s / xseq n ≤ 1 / 2 ∧
      (Real.log (xseq n)) ^ 2 / (xseq n) ^ (1 - β) ≤ 1 ∧
      Real.log (xseq n) / (xseq n) ^ (α - β) ≤ 1 := by
    have hlim1 : Tendsto (fun x : ℝ => 2 * a * (Real.log x / x)) atTop (𝓝 0) := by
      have h0 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := zero_lt_one)).const_mul (2 * a)
      rw [mul_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.rpow_one]
    have hlim2 : Tendsto (fun x : ℝ => C_s / x) atTop (𝓝 0) := by
      have h0 := tendsto_inv_atTop_zero.const_mul C_s
      rw [mul_zero] at h0
      exact h0.congr fun x => by rw [div_eq_mul_inv]
    have hlim3 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ (1 - β)) atTop (𝓝 0) := by
      have hbase := _root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos h1_sub_β)
      have hsq := hbase.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at hsq
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ ((1 - β) / 2)) 2, ← Real.rpow_mul hx.le,
        show (1 - β) / 2 * (2 : ℕ) = 1 - β by push_cast; ring]
    have hlim4 := _root_.RHTower.tendsto_log_div_rpow_atTop (ha := hα_sub_β)
    filter_upwards [(hlim1.comp hx_top).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hlim2.comp hx_top).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (hlim3.comp hx_top).eventually (Iic_mem_nhds zero_lt_one),
      (hlim4.comp hx_top).eventually (Iic_mem_nhds zero_lt_one)] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hev_decay
  obtain ⟨N_d, hN_d⟩ := hev_decay
  set M₁ : ℕ := max (max N₀ N_s) N_d
  set C_oct : ℝ := 16 * a ^ 2 + C_s ^ 2 + C_s + 4 * a * c / δ + 2 * c / δ + c * C_s
  have hC_oct_pos : 0 < C_oct := by dsimp only [C_oct]; positivity
  let r : ℕ → ℝ := fun k => Real.log (bornMass σ k / smoothMassRealC c₀ σ ((k + 2 : ℕ) : ℝ))
  have hoct : ∀ m : ℕ, M₁ ≤ m → |r (2 * m + 2) - r m| ≤ C_oct * ((m + 2 : ℕ) : ℝ) ^ (-β) := by
    intro m hm
    have hm_N0 : N₀ ≤ m := le_trans (le_trans (le_max_left N₀ N_s) (le_max_left _ N_d)) hm
    have hm_Ns : N_s ≤ m := le_trans (le_trans (le_max_right N₀ N_s) (le_max_left _ N_d)) hm
    have hm_Nd : N_d ≤ m := le_trans (le_max_right _ N_d) hm
    have hm4 : 4 ≤ m := le_trans hNs4 hm_Ns
    set K : ℕ := 2 * m + 2
    have hmK : m ≤ K := by omega
    set xm : ℝ := ((m + 2 : ℕ) : ℝ)
    have hxm_ge6 : (6 : ℝ) ≤ xm := by dsimp only [xm]; exact_mod_cast (by omega : 6 ≤ m + 2)
    have hxm_pos : 0 < xm := by linarith only [hxm_ge6]
    have hlog_xm_ge1 : 1 ≤ Real.log xm := by
      have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
      have h1 := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxm_ge6)
      rwa [Real.log_exp] at h1
    obtain ⟨_, _, hlog2_xm, hlog_αβ_xm⟩ := hN_d m hm_Nd
    change (Real.log xm) ^ 2 / xm ^ (1 - β) ≤ 1 at hlog2_xm
    change Real.log xm / xm ^ (α - β) ≤ 1 at hlog_αβ_xm
    let u_d : ℕ → ℝ := fun n => 1 - bornMass σ n / bornMass σ (n + 1)
    let u_s : ℕ → ℝ := fun n =>
      1 - smoothMassRealC c₀ σ ((n + 2 : ℕ) : ℝ) / smoothMassRealC c₀ σ ((n + 3 : ℕ) : ℝ)
    let E : ℕ → ℂ := fun n => bornCoefficient σ t k₀ n - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n
    let g : ℕ → ℂ := fun n => ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n)⁻¹
    have htel_r : r K - r m = ∑ n ∈ Finset.Ico m K, (r (n + 1) - r n) := by
      have htel_gen : ∀ k : ℕ, m ≤ k → r k - r m = ∑ n ∈ Finset.Ico m k, (r (n + 1) - r n) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m ≤ m + d := by omega
          rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ← ih hmd]; ring
      exact htel_gen K hmK
    have hr_step : ∀ n ∈ Finset.Ico m K,
        r (n + 1) - r n =
          ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n)) +
            (u_d n - u_s n) := by
      intro n hn
      have hn_Ns : N_s ≤ n := le_trans hm_Ns (Finset.mem_Ico.mp hn).1
      obtain ⟨hH_n, hM_n, _, _, _, _, _, _, _, _, _⟩ := hstep n hn_Ns
      obtain ⟨hH_n1, hM_n1, _, _, _, _, _, _, _, _, _⟩ := hstep (n + 1) (by omega)
      have hcast3 : ((n + 1 + 2 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
      have h1_ud : 1 - u_d n = bornMass σ n / bornMass σ (n + 1) := by dsimp only [u_d]; ring
      have h1_us : 1 - u_s n =
          smoothMassRealC c₀ σ ((n + 2 : ℕ) : ℝ) / smoothMassRealC c₀ σ ((n + 3 : ℕ) : ℝ) := by
        dsimp only [u_s]; ring
      dsimp only [r]
      rw [hcast3, h1_ud, h1_us, Real.log_div hM_n1.ne' hH_n1.ne', Real.log_div hM_n.ne' hH_n.ne',
        Real.log_div hM_n.ne' hM_n1.ne', Real.log_div hH_n.ne' hH_n1.ne']; ring
    have hud_bound : ∀ n ∈ Finset.Ico m K,
        0 ≤ u_d n ∧ u_d n ≤ 1 / 2 ∧ u_d n ≤ 4 * a * Real.log xm / xm := by
      intro n hn
      have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_lt : n < K := (Finset.mem_Ico.mp hn).2
      obtain ⟨hud_half_raw, _, _, _⟩ := hN_d n (le_trans hm_Nd hn_m)
      obtain ⟨_, hud_nn, hud_le⟩ := hdisc_step n (by omega)
      obtain ⟨_, _, _, _, hM_n1_lo, _, _, _, _, _, _⟩ := hstep (n + 1) (by omega)
      set xn : ℝ := ((n + 2 : ℕ) : ℝ)
      set xn1 : ℝ := ((n + 3 : ℕ) : ℝ)
      have hxn_ge_xm : xm ≤ xn := by dsimp only [xm, xn]; exact_mod_cast (by omega : m + 2 ≤ n + 2)
      have hxn_pos : 0 < xn := lt_of_lt_of_le hxm_pos hxn_ge_xm
      have hxn1_pos : 0 < xn1 := by dsimp only [xn1]; positivity
      have hxn1_le_2xm : xn1 ≤ 2 * xm := by
        dsimp only [xm, xn1]; exact_mod_cast (by omega : n + 3 ≤ 2 * (m + 2))
      have hlog_xn1_pos : 0 < Real.log xn1 :=
        Real.log_pos (by dsimp only [xn1]; exact_mod_cast (by omega : 1 < n + 3))
      have hstep_b : xn1 ^ (-(2 * σ)) / bornMass σ (n + 1) ≤ 2 * a * Real.log xn1 / xn1 := by
        have h1 : xn1 ^ (-(2 * σ)) / bornMass σ (n + 1) ≤
            xn1 ^ (-(2 * σ)) / (xn1 ^ a / (2 * a * Real.log xn1)) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hxn1_pos.le _)
            (div_pos (Real.rpow_pos_of_pos hxn1_pos a) (by positivity)) hM_n1_lo
        refine h1.trans (le_of_eq ?_)
        have hxa_split : xn1 ^ a = xn1 ^ (-(2 * σ)) * xn1 := by
          rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hxn1_pos, Real.rpow_one]
        rw [hxa_split]
        have hrp_ne : xn1 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hxn1_pos _).ne'
        field_simp [hrp_ne, hlog_xn1_pos.ne', hxn1_pos.ne', ha0.ne']
      have hud_le_xn1 : u_d n ≤ 2 * a * Real.log xn1 / xn1 := hud_le.trans hstep_b
      have hlog_div_anti : Real.log xn1 / xn1 ≤ Real.log xn / xn := by
        have hxn_e : Real.exp 1 ≤ xn := by
          have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
          exact hexp_lt6.trans (hxm_ge6.trans hxn_ge_xm)
        have hxn_le_xn1 : xn ≤ xn1 := by dsimp only [xn, xn1]; exact_mod_cast (by omega : n + 2 ≤ n + 3)
        have hint : IntervalIntegrable (fun t : ℝ => (1 - Real.log t) / t ^ 2) volume xn xn1 :=
          (ContinuousOn.div
            (continuousOn_const.sub (ContinuousOn.log (continuousOn_id : ContinuousOn (fun t : ℝ => t) (Icc xn xn1))
              fun t ht => (by linarith only [hxn_pos, ht.1] : t ≠ 0)))
            (continuousOn_id.pow 2)
            fun t ht => pow_ne_zero 2 (by linarith only [hxn_pos, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hxn_le_xn1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => by
            rw [Set.uIcc_of_le hxn_le_xn1] at ht
            have ht0 : 0 < t := lt_of_lt_of_le hxn_pos ht.1
            exact ((Real.hasDerivAt_log ht0.ne').div (hasDerivAt_id' t) ht0.ne').congr_deriv
              (by field_simp [ht0.ne'])) hint
        simp only [Pi.div_apply] at hftc
        have hnonpos : ∫ t in xn..xn1, (1 - Real.log t) / t ^ 2 ≤ 0 := by
          have hnn : 0 ≤ ∫ t in xn..xn1, -((1 - Real.log t) / t ^ 2) :=
            intervalIntegral.integral_nonneg hxn_le_xn1 fun t ht => by
              have hlg1 : 1 ≤ Real.log t := by
                have h := Real.log_le_log (Real.exp_pos 1) (hxn_e.trans ht.1)
                rwa [Real.log_exp] at h
              exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith only [hlg1]) (sq_nonneg t))
          rw [intervalIntegral.integral_neg] at hnn; linarith only [hnn]
        linarith only [hftc, hnonpos]
      have hud_half : u_d n ≤ 1 / 2 := by
        have h1 : 2 * a * (Real.log xn1 / xn1) ≤ 2 * a * (Real.log xn / xn) :=
          mul_le_mul_of_nonneg_left hlog_div_anti (by positivity)
        change 2 * a * (Real.log xn / xn) ≤ 1 / 2 at hud_half_raw
        linarith only [hud_le_xn1, h1, hud_half_raw,
          show 2 * a * Real.log xn1 / xn1 = 2 * a * (Real.log xn1 / xn1) by ring]
      have hlog_xn1_le : Real.log xn1 ≤ 2 * Real.log xm := by
        have h1 := Real.log_le_log hxn1_pos hxn1_le_2xm
        rw [Real.log_mul two_ne_zero hxm_pos.ne'] at h1
        have hlog2_le1 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
        linarith only [h1, hlog2_le1, hlog_xm_ge1]
      have hud_xm : u_d n ≤ 4 * a * Real.log xm / xm := by
        calc u_d n ≤ 2 * a * Real.log xn1 / xn1 := hud_le_xn1
          _ ≤ (2 * a * (2 * Real.log xm)) / xm :=
              div_le_div_of_le_of_le' (by positivity)
                (mul_le_mul_of_nonneg_left hlog_xn1_le (by positivity))
                hxm_pos (by dsimp only [xm, xn1]; exact_mod_cast (by omega : m + 2 ≤ n + 3))
          _ = 4 * a * Real.log xm / xm := by ring
      exact ⟨hud_nn, hud_half, hud_xm⟩
    have hcard_Ico : ((Finset.Ico m K).card : ℝ) = xm := by
      rw [Nat.card_Ico]; dsimp only [K, xm]; exact_mod_cast (by omega : 2 * m + 2 - m = m + 2)
    have hquad_sum : |∑ n ∈ Finset.Ico m K,
        ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))| ≤
        (16 * a ^ 2 + C_s ^ 2) * xm ^ (-β) := by
      have hterm : ∀ n ∈ Finset.Ico m K,
          |(-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n)| ≤
            (16 * a ^ 2 * (Real.log xm) ^ 2 + C_s ^ 2) / xm ^ 2 := by
        intro n hn
        have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
        obtain ⟨hud0, hud_half, hud_xm⟩ := hud_bound n hn
        obtain ⟨_, _, _, _, _, _, _, hus0, hus_le, _, _⟩ := hstep n (le_trans hm_Ns hn_m)
        set xn : ℝ := ((n + 2 : ℕ) : ℝ)
        have hxn_ge : xm ≤ xn := by dsimp only [xm, xn]; exact_mod_cast (by omega : m + 2 ≤ n + 2)
        have hus_xm : u_s n ≤ C_s / xm :=
          hus_le.trans (div_le_div_of_nonneg_left hCs_pos.le hxm_pos hxn_ge)
        have hus_half : u_s n ≤ 1 / 2 := hus_le.trans (hN_d n (le_trans hm_Nd hn_m)).2.1
        have hqd := (neg_log_one_sub_sub_le_sq' hud0 hud_half).trans (pow_le_pow_left₀ hud0 hud_xm 2)
        have hqs := (neg_log_one_sub_sub_le_sq' hus0 hus_half).trans (pow_le_pow_left₀ hus0 hus_xm 2)
        calc |(-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n)|
            ≤ |-Real.log (1 - u_d n) - u_d n| + |-Real.log (1 - u_s n) - u_s n| := abs_sub _ _
          _ ≤ (4 * a * Real.log xm / xm) ^ 2 + (C_s / xm) ^ 2 := add_le_add hqd hqs
          _ = (16 * a ^ 2 * (Real.log xm) ^ 2 + C_s ^ 2) / xm ^ 2 := by ring
      have hsum1 : |∑ n ∈ Finset.Ico m K,
          ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))| ≤
          (16 * a ^ 2 * (Real.log xm) ^ 2 + C_s ^ 2) / xm := by
        calc |∑ n ∈ Finset.Ico m K,
              ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))|
            ≤ ∑ n ∈ Finset.Ico m K,
                |(-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ico m K, ((16 * a ^ 2 * (Real.log xm) ^ 2 + C_s ^ 2) / xm ^ 2) :=
              Finset.sum_le_sum hterm
          _ = xm * ((16 * a ^ 2 * (Real.log xm) ^ 2 + C_s ^ 2) / xm ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]
          _ = (16 * a ^ 2 * (Real.log xm) ^ 2 + C_s ^ 2) / xm := by
              field_simp [hxm_pos.ne']
      have hpow_split : xm = xm ^ (1 - β) * xm ^ β := by
        rw [← Real.rpow_add hxm_pos, show 1 - β + β = 1 by ring, Real.rpow_one]
      have hx1β_ge1 : 1 ≤ xm ^ (1 - β) :=
        Real.one_le_rpow (by linarith only [hxm_ge6]) h1_sub_β.le
      have hxmβ_pos : 0 < xm ^ β := Real.rpow_pos_of_pos hxm_pos β
      have h1 : (Real.log xm) ^ 2 ≤ xm ^ (1 - β) :=
        (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog2_xm
      calc |∑ n ∈ Finset.Ico m K,
            ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))|
          ≤ (16 * a ^ 2 * xm ^ (1 - β) + C_s ^ 2 * xm ^ (1 - β)) / (xm ^ (1 - β) * xm ^ β) := by
            refine hsum1.trans ?_
            rw [← hpow_split]
            refine div_le_div_of_nonneg_right ?_ hxm_pos.le
            nlinarith only [h1, hx1β_ge1, sq_nonneg a, sq_nonneg C_s]
        _ = (16 * a ^ 2 + C_s ^ 2) * xm ^ (-β) := by
            rw [Real.rpow_neg hxm_pos.le]
            have h1β_ne : (xm ^ (1 - β)) ≠ 0 := (Real.rpow_pos_of_pos hxm_pos _).ne'
            field_simp [h1β_ne, hxmβ_pos.ne']
    let d_cross : ℕ → ℂ := fun n =>
      ((u_d n : ℂ) * E n) / ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n)
    let d_rot : ℕ → ℂ := fun n =>
      (renormSmoothBornCoefficient c₁ c₀ σ t k₀ (n + 1) - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n) /
          ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n) -
        (u_s n : ℂ)
    have hdecomp : ∀ n ∈ Finset.Ico m K,
        (u_d n : ℂ) - (u_s n : ℂ) = d_cross n + (E (n + 1) - E n) * g n + d_rot n := by
      intro n hn
      have hn_Ns : N_s ≤ n := le_trans hm_Ns (Finset.mem_Ico.mp hn).1
      obtain ⟨_, _, _, _, _, hBsm_n, hB_n, _, _, _, _⟩ := hstep n hn_Ns
      obtain ⟨hc_ud, _, _⟩ := hdisc_step n (by omega)
      set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
      set B_d0 : ℂ := bornCoefficient σ t k₀ n
      set B_d1 : ℂ := bornCoefficient σ t k₀ (n + 1)
      set B_s0 : ℂ := renormSmoothBornCoefficient c₁ c₀ σ t k₀ n
      set B_s1 : ℂ := renormSmoothBornCoefficient c₁ c₀ σ t k₀ (n + 1)
      have hz_norm : ‖z₃‖ = 1 := by dsimp only [z₃]; rw [norm_zpow, Circle.norm_coe, one_zpow]
      have hden_s : z₃ - B_s0 ≠ 0 := fun h => by
        have hge := norm_sub_norm_le z₃ B_s0; rw [h, norm_zero, hz_norm] at hge
        linarith only [hge, hBsm_n, hδ_pos]
      have hden_d : z₃ - B_d0 ≠ 0 := fun h => by
        have hge := norm_sub_norm_le z₃ B_d0; rw [h, norm_zero, hz_norm] at hge
        linarith only [hge, hB_n, hδ_pos]
      have hud_c : (u_d n : ℂ) = (B_d1 - B_d0) / (z₃ - B_d0) := hc_ud
      change (u_d n : ℂ) - (u_s n : ℂ) =
        ((u_d n : ℂ) * (B_d0 - B_s0)) / (z₃ - B_s0) +
          ((B_d1 - B_s1) - (B_d0 - B_s0)) * (z₃ - B_s0)⁻¹ +
          ((B_s1 - B_s0) / (z₃ - B_s0) - (u_s n : ℂ))
      rw [hud_c]
      field_simp [hden_s, hden_d]; ring
    have hcross_sum : ‖∑ n ∈ Finset.Ico m K, d_cross n‖ ≤ 4 * a * c / δ * xm ^ (-β) := by
      have hterm : ∀ n ∈ Finset.Ico m K,
          ‖d_cross n‖ ≤ (4 * a * c / δ) * Real.log xm * xm ^ (-1 - α) := by
        intro n hn
        have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
        obtain ⟨hud0, _, hud_xm⟩ := hud_bound n hn
        obtain ⟨_, _, _, _, _, hBsm_n, _, _, _, _, _⟩ := hstep n (le_trans hm_Ns hn_m)
        have he_n := herr n (le_trans hm_N0 hn_m)
        set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
        have hz_norm : ‖z₃‖ = 1 := by dsimp only [z₃]; rw [norm_zpow, Circle.norm_coe, one_zpow]
        have hden_ge : δ ≤ ‖z₃ - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖ := by
          have h := norm_sub_norm_le z₃ (renormSmoothBornCoefficient c₁ c₀ σ t k₀ n)
          rw [hz_norm] at h; linarith only [h, hBsm_n]
        have hpow_le : (((n + 2 : ℕ) : ℝ)) ^ (-α) ≤ xm ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hxm_pos
            (by dsimp only [xm]; exact_mod_cast (by omega : m + 2 ≤ n + 2)) (by linarith only [_hα0])
        dsimp only [d_cross]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hud0]
        calc u_d n * ‖E n‖ / ‖z₃ - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖
            ≤ ((4 * a * Real.log xm / xm) * (c * xm ^ (-α))) / δ :=
              div_le_div_of_le_of_le' (by positivity)
                (mul_le_mul hud_xm (he_n.trans (mul_le_mul_of_nonneg_left hpow_le hc.le))
                  (norm_nonneg _) (by positivity)) hδ_pos hden_ge
          _ = (4 * a * c / δ) * Real.log xm * (xm⁻¹ * xm ^ (-α)) := by ring
          _ = (4 * a * c / δ) * Real.log xm * xm ^ (-1 - α) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hxm_pos, show -1 + -α = -1 - α by ring]
      have hlog_le : Real.log xm ≤ xm ^ (α - β) :=
        (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog_αβ_xm
      calc ‖∑ n ∈ Finset.Ico m K, d_cross n‖
          ≤ ∑ n ∈ Finset.Ico m K, ‖d_cross n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico m K, ((4 * a * c / δ) * Real.log xm * xm ^ (-1 - α)) :=
            Finset.sum_le_sum hterm
        _ = (4 * a * c / δ) * Real.log xm * (xm ^ (1 : ℝ) * xm ^ (-1 - α)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, Real.rpow_one]; ring
        _ = (4 * a * c / δ) * Real.log xm * xm ^ (-α) := by
            rw [← Real.rpow_add hxm_pos, show (1 : ℝ) + (-1 - α) = -α by ring]
        _ ≤ (4 * a * c / δ) * xm ^ (α - β) * xm ^ (-α) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (Real.rpow_nonneg hxm_pos.le _)
        _ = 4 * a * c / δ * xm ^ (-β) := by
            rw [mul_assoc, ← Real.rpow_add hxm_pos, show α - β + -α = -β by ring]
    have hmain_sum : ‖∑ n ∈ Finset.Ico m K, (E (n + 1) - E n) * g n‖ ≤
        (2 * c / δ + c * C_s) * xm ^ (-β) := by
      rw [sum_Ico_diff_mul_eq' E g hmK]
      have hg_bound : ∀ k : ℕ, N_s ≤ k → ‖g k‖ ≤ 1 / δ := by
        intro k hk
        obtain ⟨_, _, _, _, _, hBsm_k, _, _, _, _, _⟩ := hstep k hk
        set z_k : ℂ := (phase t (k + 3) : ℂ) ^ (-k₀)
        have hzk : ‖z_k‖ = 1 := by dsimp only [z_k]; rw [norm_zpow, Circle.norm_coe, one_zpow]
        have hden_ge : δ ≤ ‖z_k - renormSmoothBornCoefficient c₁ c₀ σ t k₀ k‖ := by
          have h := norm_sub_norm_le z_k (renormSmoothBornCoefficient c₁ c₀ σ t k₀ k)
          rw [hzk] at h; linarith only [h, hBsm_k]
        dsimp only [g]; rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le hδ_pos hden_ge
      have hxm_β_le : xm ^ (-α) ≤ xm ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hxm_ge6]) (by linarith only [hβα])
      have hEK : ‖E K * g K‖ ≤ (c / δ) * xm ^ (-β) := by
        rw [norm_mul]
        have heK := herr K (le_trans hm_N0 hmK)
        have hgK := hg_bound K (le_trans hm_Ns hmK)
        have hpK : (((K + 2 : ℕ) : ℝ)) ^ (-α) ≤ xm ^ (-β) :=
          (Real.rpow_le_rpow_of_nonpos hxm_pos
            (by dsimp only [K, xm]; exact_mod_cast (by omega : m + 2 ≤ 2 * m + 2 + 2))
            (by linarith only [_hα0])).trans hxm_β_le
        calc ‖E K‖ * ‖g K‖ ≤ (c * xm ^ (-β)) * (1 / δ) :=
              mul_le_mul (heK.trans (mul_le_mul_of_nonneg_left hpK hc.le)) hgK
                (norm_nonneg _) (by positivity)
          _ = (c / δ) * xm ^ (-β) := by ring
      have hEm : ‖E m * g m‖ ≤ (c / δ) * xm ^ (-β) := by
        rw [norm_mul]
        calc ‖E m‖ * ‖g m‖ ≤ (c * xm ^ (-β)) * (1 / δ) :=
              mul_le_mul ((herr m hm_N0).trans (mul_le_mul_of_nonneg_left hxm_β_le hc.le))
                (hg_bound m hm_Ns) (norm_nonneg _) (by positivity)
          _ = (c / δ) * xm ^ (-β) := by ring
      have hsbp : ‖∑ n ∈ Finset.Ico m K, E (n + 1) * (g (n + 1) - g n)‖ ≤ c * C_s * xm ^ (-β) := by
        have hterm : ∀ n ∈ Finset.Ico m K,
            ‖E (n + 1) * (g (n + 1) - g n)‖ ≤ c * C_s * xm ^ (-1 - β) := by
          intro n hn
          have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hgd⟩ := hstep n (le_trans hm_Ns hn_m)
          have he1 := herr (n + 1) (by omega)
          have hp1 : (((n + 1 + 2 : ℕ) : ℝ)) ^ (-α) ≤ xm ^ (-β) :=
            (Real.rpow_le_rpow_of_nonpos hxm_pos
              (by dsimp only [xm]; exact_mod_cast (by omega : m + 2 ≤ n + 1 + 2))
              (by linarith only [_hα0])).trans hxm_β_le
          have hgd_xm : ‖g (n + 1) - g n‖ ≤ C_s / xm := by
            dsimp only [g]
            rw [show n + 1 + 3 = n + 4 by omega]
            exact hgd.trans (div_le_div_of_nonneg_left hCs_pos.le hxm_pos
              (by dsimp only [xm]; exact_mod_cast (by omega : m + 2 ≤ n + 2)))
          rw [norm_mul]
          calc ‖E (n + 1)‖ * ‖g (n + 1) - g n‖
              ≤ (c * xm ^ (-β)) * (C_s / xm) :=
                mul_le_mul (he1.trans (mul_le_mul_of_nonneg_left hp1 hc.le)) hgd_xm
                  (norm_nonneg _) (by positivity)
            _ = c * C_s * (xm ^ (-β) * xm ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
            _ = c * C_s * xm ^ (-1 - β) := by
                rw [← Real.rpow_add hxm_pos, show -β + -1 = -1 - β by ring]
        calc ‖∑ n ∈ Finset.Ico m K, E (n + 1) * (g (n + 1) - g n)‖
            ≤ ∑ n ∈ Finset.Ico m K, ‖E (n + 1) * (g (n + 1) - g n)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico m K, (c * C_s * xm ^ (-1 - β)) := Finset.sum_le_sum hterm
          _ = c * C_s * (xm ^ (1 : ℝ) * xm ^ (-1 - β)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, Real.rpow_one]; ring
          _ = c * C_s * xm ^ (-β) := by
              rw [← Real.rpow_add hxm_pos, show (1 : ℝ) + (-1 - β) = -β by ring]
      have htri1 := norm_sub_le (E K * g K - E m * g m)
        (∑ n ∈ Finset.Ico m K, E (n + 1) * (g (n + 1) - g n))
      have htri2 := norm_sub_le (E K * g K) (E m * g m)
      linarith only [htri1, htri2, hEK, hEm, hsbp,
        show (c / δ) * xm ^ (-β) + (c / δ) * xm ^ (-β) + c * C_s * xm ^ (-β) =
          (2 * c / δ + c * C_s) * xm ^ (-β) by ring]
    have hrot_sum : ‖∑ n ∈ Finset.Ico m K, d_rot n‖ ≤ C_s * xm ^ (-β) := by
      have hterm : ∀ n ∈ Finset.Ico m K, ‖d_rot n‖ ≤ C_s / xm ^ 2 := by
        intro n hn
        have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
        obtain ⟨_, _, _, _, _, _, _, _, _, hrot_n, _⟩ := hstep n (le_trans hm_Ns hn_m)
        dsimp only [d_rot, u_s]
        rw [norm_sub_rev]
        exact hrot_n.trans (div_le_div_of_nonneg_left hCs_pos.le (pow_pos hxm_pos 2)
          (pow_le_pow_left₀ hxm_pos.le
            (by dsimp only [xm]; exact_mod_cast (by omega : m + 2 ≤ n + 2)) 2))
      have hxm_inv_le : xm⁻¹ ≤ xm ^ (-β) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hxm_ge6]) (by linarith only [hβ_half])
      calc ‖∑ n ∈ Finset.Ico m K, d_rot n‖
          ≤ ∑ n ∈ Finset.Ico m K, ‖d_rot n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico m K, (C_s / xm ^ 2) := Finset.sum_le_sum hterm
        _ = C_s * xm⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]; field_simp [hxm_pos.ne']
        _ ≤ C_s * xm ^ (-β) := mul_le_mul_of_nonneg_left hxm_inv_le hCs_pos.le
    have hlin_sum : |∑ n ∈ Finset.Ico m K, (u_d n - u_s n)| ≤
        (C_s + 4 * a * c / δ + 2 * c / δ + c * C_s) * xm ^ (-β) := by
      have hreal_le_norm : |∑ n ∈ Finset.Ico m K, (u_d n - u_s n)| =
          ‖∑ n ∈ Finset.Ico m K, ((u_d n : ℂ) - (u_s n : ℂ))‖ := by
        have hcast : ((∑ n ∈ Finset.Ico m K, (u_d n - u_s n) : ℝ) : ℂ) =
            ∑ n ∈ Finset.Ico m K, ((u_d n : ℂ) - (u_s n : ℂ)) := by push_cast; rfl
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib] at hreal_le_norm
      have htri_a := norm_add_le
        (∑ n ∈ Finset.Ico m K, d_cross n + ∑ n ∈ Finset.Ico m K, (E (n + 1) - E n) * g n)
        (∑ n ∈ Finset.Ico m K, d_rot n)
      have htri_b := norm_add_le
        (∑ n ∈ Finset.Ico m K, d_cross n)
        (∑ n ∈ Finset.Ico m K, (E (n + 1) - E n) * g n)
      linarith only [hreal_le_norm, htri_a, htri_b, hcross_sum, hmain_sum, hrot_sum,
        show 4 * a * c / δ * xm ^ (-β) + (2 * c / δ + c * C_s) * xm ^ (-β) + C_s * xm ^ (-β) =
          (C_s + 4 * a * c / δ + 2 * c / δ + c * C_s) * xm ^ (-β) by ring]
    rw [htel_r, Finset.sum_congr rfl hr_step, Finset.sum_add_distrib]
    calc |(∑ n ∈ Finset.Ico m K,
              ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))) +
            ∑ n ∈ Finset.Ico m K, (u_d n - u_s n)|
        ≤ |∑ n ∈ Finset.Ico m K,
              ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))| +
            |∑ n ∈ Finset.Ico m K, (u_d n - u_s n)| := abs_add_le _ _
      _ ≤ (16 * a ^ 2 + C_s ^ 2) * xm ^ (-β) +
            (C_s + 4 * a * c / δ + 2 * c / δ + c * C_s) * xm ^ (-β) :=
          add_le_add hquad_sum hlin_sum
      _ = C_oct * xm ^ (-β) := by dsimp only [C_oct]; ring
  -- Geometric dyadic summation for `r m`
  have hH_asymp := (smoothMassRealC_asymptotic c₀ hσ0 hσ1).comp hx_top
  have hM_asymp : Tendsto (fun n : ℕ =>
      bornMass σ n * (a * Real.log (xseq n) / (xseq n) ^ a)) atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, xseq]
    have hcut : cutoff ((n + 2 : ℕ) : ℝ) = n := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, mul_div_assoc]
    have hsum_eq : (∑ p ∈ primes n, (p : ℝ) ^ (a - 1)) = ∑ p ∈ primes n, bornWeight σ p :=
      Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    rw [hsum_eq]
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hquot := hM_asymp.div hH_asymp one_ne_zero
    rw [div_one] at hquot
    have hlog_lim := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    rw [Real.log_one] at hlog_lim
    refine hlog_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply, Pi.div_apply, r, xseq]
    have hxn_gt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hsc_ne : a * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ a ≠ 0 :=
      (div_pos (mul_pos ha0 (Real.log_pos hxn_gt1))
        (Real.rpow_pos_of_pos (zero_lt_one.trans hxn_gt1) a)).ne'
    rw [mul_div_mul_right _ _ hsc_ne]
  let τ : ℕ → ℕ := fun k => 2 * k + 2
  have hτ_ge : ∀ (j k : ℕ), k + j ≤ τ^[j] k := by
    intro j; induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k; have h := ih k; rw [Function.iterate_succ_apply']
      change k + (j + 1) ≤ 2 * (τ^[j] k) + 2; omega
  have hτ_x : ∀ (j k : ℕ), xseq (τ^[j] k) = (2 : ℝ) ^ j * xseq k := by
    intro j; induction j with
    | zero => intro k; simp [xseq]
    | succ j ih =>
      intro k; rw [Function.iterate_succ_apply', pow_succ']
      have hk := ih k; dsimp only [xseq, τ] at hk ⊢; push_cast at hk ⊢; linarith only [hk]
  set q : ℝ := (2 : ℝ) ^ (-β)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hβ0])
  have h1q_pos : 0 < 1 - q := by linarith only [hq_lt1]
  have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range K, q ^ j ≤ 1 / (1 - q) := by
    intro K
    have hid : (1 - q) * ∑ j ∈ Finset.range K, q ^ j = 1 - q ^ K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    exact (le_div_iff₀' h1q_pos).mpr (by rw [hid]; linarith only [pow_nonneg hq_pos.le K])
  set C_r : ℝ := C_oct / (1 - q)
  have hC_r_pos : 0 < C_r := div_pos hC_oct_pos h1q_pos
  have hr_bound : ∀ m : ℕ, M₁ ≤ m → |r m| ≤ C_r * (xseq m) ^ (-β) := by
    intro m hm
    have hK_bound : ∀ K : ℕ, |r m - r (τ^[K] m)| ≤ C_r * (xseq m) ^ (-β) := by
      intro K
      have htel : r m - r (τ^[K] m) = ∑ j ∈ Finset.range K, (r (τ^[j] m) - r (τ (τ^[j] m))) := by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, Function.iterate_succ_apply', ← ih]; ring
      rw [htel]
      have hterm : ∀ j ∈ Finset.range K,
          |r (τ^[j] m) - r (τ (τ^[j] m))| ≤ C_oct * (xseq m) ^ (-β) * q ^ j := by
        intro j _
        have hkj : M₁ ≤ τ^[j] m := le_trans hm (le_trans (Nat.le_add_right m j) (hτ_ge j m))
        have ho := hoct (τ^[j] m) hkj
        rw [abs_sub_comm] at ho
        have hx_pow : (((τ^[j] m + 2 : ℕ) : ℝ)) ^ (-β) = (xseq m) ^ (-β) * q ^ j := by
          change (xseq (τ^[j] m)) ^ (-β) = _
          rw [hτ_x j m, Real.mul_rpow (pow_nonneg zero_le_two j) (by dsimp only [xseq]; positivity),
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            mul_comm (j : ℝ) (-β), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          dsimp only [q]; ring
        rw [hx_pow, ← mul_assoc] at ho
        exact ho
      calc |∑ j ∈ Finset.range K, (r (τ^[j] m) - r (τ (τ^[j] m)))|
          ≤ ∑ j ∈ Finset.range K, |r (τ^[j] m) - r (τ (τ^[j] m))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range K, (C_oct * (xseq m) ^ (-β) * q ^ j) := Finset.sum_le_sum hterm
        _ = C_oct * (xseq m) ^ (-β) * ∑ j ∈ Finset.range K, q ^ j := by rw [← Finset.mul_sum]
        _ ≤ C_oct * (xseq m) ^ (-β) * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left (hgeom K)
              (mul_nonneg hC_oct_pos.le (Real.rpow_nonneg (by dsimp only [xseq]; positivity) _))
        _ = C_r * (xseq m) ^ (-β) := by dsimp only [C_r]; ring
    have hτ_top : Tendsto (fun K : ℕ => τ^[K] m) atTop atTop :=
      tendsto_atTop_mono (fun K => le_trans (Nat.le_add_left K m) (hτ_ge K m)) tendsto_id
    have hlim_K : Tendsto (fun K : ℕ => |r m - r (τ^[K] m)|) atTop (𝓝 |r m|) := by
      have hs := ((tendsto_const_nhds (x := r m)).sub (hr_lim.comp hτ_top)).abs
      rwa [sub_zero] at hs
    exact le_of_tendsto hlim_K (Eventually.of_forall hK_bound)
  have hev_M2 : ∀ᶠ m : ℕ in atTop,
      1 / 2 ≤ smoothMassRealC c₀ σ (xseq m) * (a * Real.log (xseq m) / (xseq m) ^ a) ∧
      smoothMassRealC c₀ σ (xseq m) * (a * Real.log (xseq m) / (xseq m) ^ a) ≤ 2 ∧
      0 < bornMass σ m ∧
      C_r * (xseq m) ^ (-β) ≤ 1 / 2 := by
    have h1 := hH_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    have h2 : ∀ᶠ m : ℕ in atTop, 0 < bornMass σ m := by
      filter_upwards [eventually_ge_atTop 1] with m _
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have h3_lim : Tendsto (fun m : ℕ => C_r * (xseq m) ^ (-β)) atTop (𝓝 0) := by
      have h0 := ((tendsto_rpow_neg_atTop hβ0).comp hx_top).const_mul C_r
      rwa [mul_zero] at h0
    filter_upwards [h1, h2, h3_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m hm1 hm2 hm3
    exact ⟨hm1.1, hm1.2, hm2, hm3⟩
  rw [Filter.eventually_atTop] at hev_M2
  obtain ⟨N_m2, hN_m2⟩ := hev_M2
  set M₂ : ℕ := max (max M₁ N_m2) 2
  set C_HM : ℝ := 4 * C_r / a
  refine ⟨M₂, C_HM, by positivity, fun m hm => ?_⟩
  have hm_M1 : M₁ ≤ m := le_trans (le_trans (le_max_left M₁ N_m2) (le_max_left _ 2)) hm
  have hm_Nm2 : N_m2 ≤ m := le_trans (le_trans (le_max_right M₁ N_m2) (le_max_left _ 2)) hm
  obtain ⟨hH_lo, hH_hi, hM_pos, hCr_half⟩ := hN_m2 m hm_Nm2
  set xm : ℝ := xseq m
  have hxm_pos : 0 < xm := by dsimp only [xm, xseq]; positivity
  have hlog_pos : 0 < Real.log xm := Real.log_pos (by dsimp only [xm, xseq]; exact_mod_cast (by omega : 1 < m + 2))
  have hxa_pos : 0 < xm ^ a := Real.rpow_pos_of_pos hxm_pos a
  have hsc_pos : 0 < a * Real.log xm / xm ^ a := div_pos (mul_pos ha0 hlog_pos) hxa_pos
  have hH_pos : 0 < smoothMassRealC c₀ σ xm :=
    lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo)
  have hH_upper : smoothMassRealC c₀ σ xm ≤ 2 * xm ^ a / (a * Real.log xm) := by
    refine ((le_div_iff₀ hsc_pos).mpr hH_hi).trans (le_of_eq ?_)
    field_simp [ha0.ne', hlog_pos.ne', hxa_pos.ne']
  have hrm_le : |r m| ≤ C_r * xm ^ (-β) := hr_bound m hm_M1
  have hrm_half : |r m| ≤ 1 / 2 := hrm_le.trans hCr_half
  have hexp_rm : Real.exp (r m) = bornMass σ m / smoothMassRealC c₀ σ xm :=
    Real.exp_log (div_pos hM_pos hH_pos)
  have hdiff_eq : |smoothMassRealC c₀ σ xm - bornMass σ m| =
      smoothMassRealC c₀ σ xm * |Real.exp (r m) - 1| := by
    rw [hexp_rm, show smoothMassRealC c₀ σ xm - bornMass σ m =
      -(smoothMassRealC c₀ σ xm * (bornMass σ m / smoothMassRealC c₀ σ xm - 1)) by
      field_simp [hH_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hH_pos]
  rw [hdiff_eq]
  calc smoothMassRealC c₀ σ xm * |Real.exp (r m) - 1|
      ≤ (2 * xm ^ a / (a * Real.log xm)) * (2 * (C_r * xm ^ (-β))) :=
        mul_le_mul hH_upper
          ((abs_exp_sub_one_le_two_abs' hrm_half).trans (mul_le_mul_of_nonneg_left hrm_le zero_le_two))
          (abs_nonneg _) (by positivity)
    _ = (4 * C_r / a) * (xm ^ a * xm ^ (-β)) / Real.log xm := by ring
    _ = C_HM * xm ^ (1 - 2 * σ - β) / Real.log xm := by
        rw [← Real.rpow_add hxm_pos, show a + -β = 1 - 2 * σ - β by linarith only [ha_def]]

private theorem renorm_theta_deficit_bound_of_mass_diff_bound (c₀ : ℝ)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {β : ℝ} (_hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {M₂ : ℕ} {C_HM : ℝ} (hC_HM : 0 < C_HM)
    (hmass_diff : ∀ m : ℕ, M₂ ≤ m →
      |smoothMassRealC c₀ σ ((m + 2 : ℕ) : ℝ) - bornMass σ m| ≤
        C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β) / Real.log ((m + 2 : ℕ) : ℝ)) :
    ∃ (m₀ : ℕ) (C_fin : ℝ), 0 < C_fin ∧
      ∀ N : ℕ, m₀ ≤ N →
        ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
          C_fin * ((N + 2 : ℕ) : ℝ) ^ (1 - β) := by
  set m₀ : ℕ := max M₂ 4
  let G : ℕ → ℝ := fun j => smoothMassRealC c₀ σ ((j + 2 : ℕ) : ℝ) - bornMass σ j
  let w : ℕ → ℝ := fun j => ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ)
  have h1_sub_β : 0 < 1 - β := by linarith only [hβ_half]
  have htheta_step : ∀ j : ℕ, 4 ≤ j →
      w j * (bornMass σ (j + 1) - bornMass σ j) =
        Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) := by
    intro j _
    have hth_eq : Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) =
        if (j + 3).Prime then Real.log ((j + 3 : ℕ) : ℝ) else 0 := by
      rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
        Finset.sum_filter, Finset.sum_filter,
        show j + 3 = (j + 2) + 1 by omega, Finset.sum_Ioc_succ_top (Nat.zero_le _)]; ring
    have hbm_eq : bornMass σ (j + 1) - bornMass σ j =
        if (j + 3).Prime then ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ)) else 0 := by
      by_cases hp : (j + 3).Prime
      · have hins : primes (j + 1) = insert (j + 3) (primes j) := by
          ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
            fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
        have hnot : j + 3 ∉ primes j := fun hm => (Nat.mem_primesBelow.mp hm).1.ne rfl
        rw [if_pos hp, bornMass, hins, Finset.sum_insert hnot, bornMass, bornWeight]; ring
      · have heq_pr : primes (j + 1) = primes j := by
          ext p; simp only [primes, Nat.mem_primesBelow]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
            fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
        rw [if_neg hp, bornMass, bornMass, heq_pr, sub_self]
    rw [hth_eq, hbm_eq]; split_ifs with hp
    · dsimp only [w]
      have hpos : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
      calc ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))
          = (((j + 3 : ℕ) : ℝ) ^ (2 * σ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))) * Real.log ((j + 3 : ℕ) : ℝ) := by ring
        _ = Real.log ((j + 3 : ℕ) : ℝ) := by rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    · ring
  have hsmooth_step_ge1 : ∀ j : ℕ, 4 ≤ j →
      1 ≤ w j * (smoothMassRealC c₀ σ ((j + 3 : ℕ) : ℝ) - smoothMassRealC c₀ σ ((j + 2 : ℕ) : ℝ)) := by
    intro j _
    set x0 : ℝ := ((j + 2 : ℕ) : ℝ)
    set x1 : ℝ := ((j + 3 : ℕ) : ℝ)
    have hx0_2 : 2 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 2 ≤ j + 2)
    have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
    have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
    have hx1_pos : 0 < x1 := by linarith only [hx0_2, hx01]
    have hlog1_pos : 0 < Real.log x1 := Real.log_pos (by linarith only [hx0_2, hx1_eq])
    rw [smoothMassRealC_sub_eq_integral c₀ hσ1 hx0_2 hx01]
    have hcont : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
          (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    have hm := intervalIntegral.integral_mono_on hx01
      (intervalIntegrable_const (c := x1 ^ (-(2 * σ)) / Real.log x1)) hcont fun u hu =>
        div_le_div_of_le_of_le' (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
          (Real.rpow_le_rpow_of_nonpos (by linarith only [hx0_2, hu.1]) hu.2 (by linarith only [hσ0]))
          (Real.log_pos (by linarith only [hx0_2, hu.1])) (Real.log_le_log (by linarith only [hx0_2, hu.1]) hu.2)
    rw [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq], one_smul] at hm
    have hw_pos : 0 < w j := mul_pos (Real.rpow_pos_of_pos hx1_pos _) hlog1_pos
    have hprod := mul_le_mul_of_nonneg_left hm hw_pos.le
    have hlhs : w j * (x1 ^ (-(2 * σ)) / Real.log x1) = 1 := by
      dsimp only [w]
      change (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1) = 1
      have h1 : x1 ^ (2 * σ) * x1 ^ (-(2 * σ)) = 1 := by
        rw [← Real.rpow_add hx1_pos, add_neg_cancel, Real.rpow_zero]
      calc (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1)
          = (x1 ^ (2 * σ) * x1 ^ (-(2 * σ))) * (Real.log x1 / Real.log x1) := by ring
        _ = 1 := by rw [h1, div_self hlog1_pos.ne', one_mul]
    rwa [hlhs] at hprod
  have hw_diff_bound : ∀ j : ℕ, 4 ≤ j →
      |w (j + 1) - w j| ≤ 3 * ((j + 3 : ℕ) : ℝ) ^ (2 * σ - 1) * Real.log ((j + 3 : ℕ) : ℝ) := by
    intro j hj4
    set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
    set u1 : ℝ := ((j + 4 : ℕ) : ℝ)
    have hu0_ge7 : (7 : ℝ) ≤ u0 := by dsimp only [u0]; exact_mod_cast (by omega : 7 ≤ j + 3)
    have hu0_pos : 0 < u0 := by linarith only [hu0_ge7]
    have hu1_eq : u1 = u0 + 1 := by dsimp only [u0, u1]; push_cast; ring
    have hu01 : u0 ≤ u1 := by linarith only [hu1_eq]
    have hlog_u0_ge1 : 1 ≤ Real.log u0 := by
      have hexp_lt7 : Real.exp 1 ≤ 7 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt7.trans hu0_ge7)
      rwa [Real.log_exp] at h
    have hlog_u1_le : Real.log u1 ≤ 2 * Real.log u0 := by
      have h := log_sub_log_le_div' hu0_pos hu01
      rw [show u1 - u0 = 1 by linarith only [hu1_eq]] at h
      have hinv : 1 / u0 ≤ 1 := div_le_one_of_le₀ (by linarith only [hu0_ge7]) hu0_pos.le
      linarith only [h, hinv, hlog_u0_ge1]
    let d_fn : ℝ → ℝ := fun u => u ^ (2 * σ - 1) * (2 * σ * Real.log u + 1)
    have hint : IntervalIntegrable d_fn volume u0 u1 :=
      (ContinuousOn.mul
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hu0_ge7, hu.1] : u ≠ 0))
        ((continuousOn_const.mul (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc u0 u1))
          fun u hu => (by linarith only [hu0_ge7, hu.1] : u ≠ 0))).add
          continuousOn_const)).intervalIntegrable_of_Icc hu01
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le hu01] at hu
        have hu_pos : 0 < u := by linarith only [hu0_ge7, hu.1]
        have hd1 := Real.hasDerivAt_rpow_const (x := u) (p := 2 * σ) (Or.inl hu_pos.ne')
        have hd2 := Real.hasDerivAt_log hu_pos.ne'
        refine (hd1.mul hd2).congr_deriv ?_
        have hpow_inv : u ^ (2 * σ) * u⁻¹ = u ^ (2 * σ - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos, show 2 * σ + -1 = 2 * σ - 1 by ring]
        dsimp only [d_fn]
        rw [hpow_inv]; ring) hint
    simp only [Pi.mul_apply] at hftc
    have hd_nn : ∀ u ∈ Icc u0 u1, 0 ≤ d_fn u := fun u hu =>
      mul_nonneg (Real.rpow_nonneg (by linarith only [hu0_ge7, hu.1]) _)
        (by have hlu := Real.log_pos (by linarith only [hu0_ge7, hu.1] : (1 : ℝ) < u); nlinarith only [hσ0, hlu])
    have hdiff_nn : 0 ≤ w (j + 1) - w j := by
      dsimp only [w]
      change 0 ≤ u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0
      rw [← hftc]; exact intervalIntegral.integral_nonneg hu01 hd_nn
    rw [abs_of_nonneg hdiff_nn]
    dsimp only [w]
    change u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0 ≤ 3 * u0 ^ (2 * σ - 1) * Real.log u0
    rw [← hftc]
    have hm := intervalIntegral.integral_mono_on hu01 hint
      (intervalIntegrable_const (c := 3 * u0 ^ (2 * σ - 1) * Real.log u0)) fun u hu => by
        have hrp : u ^ (2 * σ - 1) ≤ u0 ^ (2 * σ - 1) :=
          Real.rpow_le_rpow_of_nonpos hu0_pos hu.1 (by linarith only [hσ1])
        have hlg : 2 * σ * Real.log u + 1 ≤ 3 * Real.log u0 := by
          have hlu : Real.log u ≤ 2 * Real.log u0 :=
            (Real.log_le_log (by linarith only [hu0_ge7, hu.1]) hu.2).trans hlog_u1_le
          nlinarith only [hσ0, hσ1, hlu, hlog_u0_ge1]
        dsimp only [d_fn]
        calc u ^ (2 * σ - 1) * (2 * σ * Real.log u + 1)
            ≤ u0 ^ (2 * σ - 1) * (3 * Real.log u0) :=
              mul_le_mul hrp hlg (by have hlu := Real.log_pos (by linarith only [hu0_ge7, hu.1] : (1 : ℝ) < u); nlinarith only [hσ0, hlu])
                (Real.rpow_nonneg hu0_pos.le _)
          _ = 3 * u0 ^ (2 * σ - 1) * Real.log u0 := by ring
    simpa only [intervalIntegral.integral_const, show u1 - u0 = 1 by linarith only [hu1_eq], one_smul] using hm
  set C₀ : ℝ := |((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ) - G m₀ * w m₀|
  set C_fin : ℝ := C₀ + 4 * C_HM + 3 * C_HM / (1 - β) + 1
  refine ⟨m₀, C_fin, by dsimp only [C_fin, C₀]; positivity, fun N hN => ?_⟩
  have hm0_M2 : M₂ ≤ m₀ := le_max_left M₂ 4
  have hm0_4 : 4 ≤ m₀ := le_max_right M₂ 4
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge6 : (6 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 6 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge6]
  have h1_le_xN_pow : 1 ≤ xN ^ (1 - β) := Real.one_le_rpow (by linarith only [hxN_ge6]) h1_sub_β.le
  have hstep_le : ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
      (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) +
        (G N * w N - G m₀ * w m₀ - ∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) := by
    have htel_lhs : (((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ)) -
        (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Ico m₀ N,
          (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) := by
      have htel_gen : ∀ k : ℕ, m₀ ≤ k →
          (((k + 2 : ℕ) : ℝ) - Chebyshev.theta ((k + 2 : ℕ) : ℝ)) -
            (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico m₀ k,
            (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m₀ ≤ m₀ + d := by omega
          rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd]
          have hih := ih hmd
          have hc1 : ((m₀ + d + 1 + 2 : ℕ) : ℝ) = ((m₀ + d + 3 : ℕ) : ℝ) := by push_cast; ring
          rw [hc1]; push_cast at hih ⊢; linarith only [hih]
      exact htel_gen N hN
    have hsum_le : ∑ j ∈ Finset.Ico m₀ N,
          (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) ≤
        ∑ j ∈ Finset.Ico m₀ N, (G (j + 1) - G j) * w j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hs1 := hsmooth_step_ge1 j hj4
      have ht1 := htheta_step j hj4
      dsimp only [G]
      rw [show ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) by push_cast; ring]
      linarith only [hs1, ht1,
        show (smoothMassRealC c₀ σ ((j + 3 : ℕ) : ℝ) - bornMass σ (j + 1) -
            (smoothMassRealC c₀ σ ((j + 2 : ℕ) : ℝ) - bornMass σ j)) * w j =
          w j * (smoothMassRealC c₀ σ ((j + 3 : ℕ) : ℝ) - smoothMassRealC c₀ σ ((j + 2 : ℕ) : ℝ)) -
            w j * (bornMass σ (j + 1) - bornMass σ j) by ring]
    rw [sum_Ico_diff_mul_eq' G w hN] at hsum_le
    linarith only [htel_lhs, hsum_le]
  have hGN_wN : |G N * w N| ≤ 4 * C_HM * xN ^ (1 - β) := by
    have hGN := hmass_diff N (le_trans hm0_M2 hN)
    set xN1 : ℝ := ((N + 3 : ℕ) : ℝ)
    have hxN_le1 : xN ≤ xN1 := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 2 ≤ N + 3)
    have hxN1_le2 : xN1 ≤ 2 * xN := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 3 ≤ 2 * (N + 2))
    have hlog_xN_ge1 : 1 ≤ Real.log xN := by
      have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxN_ge6)
      rwa [Real.log_exp] at h
    have hlog_xN_pos : 0 < Real.log xN := lt_of_lt_of_le zero_lt_one hlog_xN_ge1
    have hlog_xN1_le : Real.log xN1 ≤ 2 * Real.log xN := by
      have h := log_sub_log_le_div' hxN_pos hxN_le1
      rw [show xN1 - xN = 1 by dsimp only [xN, xN1]; push_cast; ring] at h
      have hinv : 1 / xN ≤ 1 := div_le_one_of_le₀ (by linarith only [hxN_ge6]) hxN_pos.le
      linarith only [h, hinv, hlog_xN_ge1]
    have hrp_2σ : xN1 ^ (2 * σ) ≤ 2 * xN ^ (2 * σ) := by
      calc xN1 ^ (2 * σ) ≤ (2 * xN) ^ (2 * σ) :=
            Real.rpow_le_rpow (hxN_pos.trans_le hxN_le1).le hxN1_le2 (by linarith only [hσ0])
        _ = (2 : ℝ) ^ (2 * σ) * xN ^ (2 * σ) := Real.mul_rpow zero_le_two hxN_pos.le
        _ ≤ 2 * xN ^ (2 * σ) := by
            have h2pow : (2 : ℝ) ^ (2 * σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hσ1])
            rw [Real.rpow_one] at h2pow
            exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hxN_pos.le _)
    have hwN_le : |w N| ≤ 4 * xN ^ (2 * σ) * Real.log xN := by
      dsimp only [w]
      have hpos : 0 ≤ xN1 ^ (2 * σ) * Real.log xN1 :=
        mul_nonneg (Real.rpow_nonneg (hxN_pos.trans_le hxN_le1).le _)
          (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1]))
      change |xN1 ^ (2 * σ) * Real.log xN1| ≤ 4 * xN ^ (2 * σ) * Real.log xN
      rw [abs_of_nonneg hpos]
      calc xN1 ^ (2 * σ) * Real.log xN1
          ≤ (2 * xN ^ (2 * σ)) * (2 * Real.log xN) :=
            mul_le_mul hrp_2σ hlog_xN1_le
              (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1])) (by positivity)
        _ = 4 * xN ^ (2 * σ) * Real.log xN := by ring
    rw [abs_mul]
    calc |G N| * |w N|
        ≤ (C_HM * xN ^ (1 - 2 * σ - β) / Real.log xN) * (4 * xN ^ (2 * σ) * Real.log xN) :=
          mul_le_mul hGN hwN_le (abs_nonneg _) (by positivity)
      _ = 4 * C_HM * (xN ^ (1 - 2 * σ - β) * xN ^ (2 * σ)) := by field_simp [hlog_xN_pos.ne']
      _ = 4 * C_HM * xN ^ (1 - β) := by
          rw [← Real.rpow_add hxN_pos, show 1 - 2 * σ - β + 2 * σ = 1 - β by ring]
  have hsbp_bound : |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)| ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    have hsum_rpow : ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ xN ^ (1 - β) / (1 - β) := by
      have hstep_int : ∀ j : ℕ, 4 ≤ j →
          ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) := by
        intro j _
        set a0 : ℝ := ((j + 2 : ℕ) : ℝ)
        set a1 : ℝ := ((j + 3 : ℕ) : ℝ)
        have ha0_pos : 0 < a0 := by dsimp only [a0]; positivity
        have ha01 : a0 ≤ a1 := by dsimp only [a0, a1]; exact_mod_cast (by omega : j + 2 ≤ j + 3)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume a0 a1 :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [ha0_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc ha01
        have hm := intervalIntegral.integral_mono_on ha01
          (intervalIntegrable_const (c := a1 ^ (-β))) hint fun u hu =>
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha0_pos hu.1) hu.2 (by linarith only [_hβ0])
        simpa only [intervalIntegral.integral_const,
          show a1 - a0 = 1 by dsimp only [a0, a1]; push_cast; ring, one_smul] using hm
      have hadj_int : ∀ k : ℕ, m₀ ≤ k →
          (∑ j ∈ Finset.Ico m₀ k, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β)) =
            ∫ u in ((m₀ + 2 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-β) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m₀ ≤ m₀ + d := by omega
          rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ih hmd]
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              ((m₀ + 2 : ℕ) : ℝ) (((m₀ + d) + 2 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + 2 ≤ m₀ + d + 2))
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              (((m₀ + d) + 2 : ℕ) : ℝ) (((m₀ + d) + 3 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ (((m₀ + d) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + d + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + d + 2 ≤ m₀ + d + 3))
          rw [show (((m₀ + d) + 1 + 2 : ℕ) : ℝ) = (((m₀ + d) + 3 : ℕ) : ℝ) by push_cast; ring]
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have htot_int : (∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β)) ≤ xN ^ (1 - β) / (1 - β) := by
        have hm2 : 2 ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
        have hmN : ((m₀ + 2 : ℕ) : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : m₀ + 2 ≤ N + 2)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1 - β) - 1)) volume ((m₀ + 2 : ℕ) : ℝ) xN :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hm2, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hmN
        have hd : ∀ u ∈ Set.uIcc ((m₀ + 2 : ℕ) : ℝ) xN,
            HasDerivAt (fun y : ℝ => y ^ (1 - β) / (1 - β)) (u ^ ((1 - β) - 1)) u := by
          intro u hu; rw [Set.uIcc_of_le hmN] at hu
          have hu0 : 0 < u := by linarith only [hm2, hu.1]
          exact ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hu0.ne')).div_const (1 - β)).congr_deriv
            (mul_div_cancel_left₀ _ h1_sub_β.ne')
        rw [show (-β : ℝ) = (1 - β) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have hnn : 0 ≤ (((m₀ + 2 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) :=
          div_nonneg (Real.rpow_nonneg (by positivity) _) h1_sub_β.le
        linarith only [hnn]
      calc ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β)
          ≤ ∑ j ∈ Finset.Ico m₀ N, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) :=
            Finset.sum_le_sum fun j hj => hstep_int j (le_trans hm0_4 (Finset.mem_Ico.mp hj).1)
        _ = ∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β) := hadj_int N hN
        _ ≤ xN ^ (1 - β) / (1 - β) := htot_int
    have hterm : ∀ j ∈ Finset.Ico m₀ N,
        |G (j + 1) * (w (j + 1) - w j)| ≤ 3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β) := by
      intro j hj
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hj_M2 : M₂ ≤ j := le_trans hm0_M2 (Finset.mem_Ico.mp hj).1
      have hGj1 := hmass_diff (j + 1) (by omega)
      have hc3 : ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
      dsimp only [G]
      rw [hc3] at hGj1 ⊢
      set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
      have hu0_pos : 0 < u0 := by dsimp only [u0]; positivity
      have hlog_u0_pos : 0 < Real.log u0 :=
        Real.log_pos (by dsimp only [u0]; exact_mod_cast (by omega : 1 < j + 3))
      rw [abs_mul]
      calc |smoothMassRealC c₀ σ u0 - bornMass σ (j + 1)| * |w (j + 1) - w j|
          ≤ (C_HM * u0 ^ (1 - 2 * σ - β) / Real.log u0) * (3 * u0 ^ (2 * σ - 1) * Real.log u0) :=
            mul_le_mul hGj1 (hw_diff_bound j hj4) (abs_nonneg _) (by positivity)
        _ = 3 * C_HM * (u0 ^ (1 - 2 * σ - β) * u0 ^ (2 * σ - 1)) := by field_simp [hlog_u0_pos.ne']
        _ = 3 * C_HM * u0 ^ (-β) := by
            rw [← Real.rpow_add hu0_pos, show 1 - 2 * σ - β + (2 * σ - 1) = -β by ring]
    calc |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)|
        ≤ ∑ j ∈ Finset.Ico m₀ N, |G (j + 1) * (w (j + 1) - w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico m₀ N, (3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β)) := Finset.sum_le_sum hterm
      _ = 3 * C_HM * ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) := by rw [← Finset.mul_sum]
      _ ≤ 3 * C_HM * (xN ^ (1 - β) / (1 - β)) := mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by ring
  have hC0_le : (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) - G m₀ * w m₀ ≤
      C₀ * xN ^ (1 - β) :=
    (le_abs_self _).trans ((mul_one C₀).symm.le.trans
      (mul_le_mul_of_nonneg_left h1_le_xN_pow (by dsimp only [C₀]; positivity)))
  have hGN_le : G N * w N ≤ 4 * C_HM * xN ^ (1 - β) := (le_abs_self _).trans hGN_wN
  have hsbp_le : -(∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := (neg_le_abs _).trans hsbp_bound
  have htot : xN - Chebyshev.theta xN ≤ (C₀ + 4 * C_HM + 3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    linarith only [hstep_le, hC0_le, hGN_le, hsbp_le]
  exact htot.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [C_fin]; linarith only) (Real.rpow_nonneg hxN_pos.le _))

/-! ### Section 4: Holomorphic Subcritical Meissel–Mertens Offset & Unconditional `σ ≥ 1 / 3` Divergence Obstruction -/

/-- **Improper Abel-error integral (`abelErrorIntegral`):** for `Re z > zeroReSup`, converges to the
subcritical Meissel–Mertens constant governing `smoothPrimeSum z x - ∑_{p ≤ x} p^{-z}`. -/
def abelErrorIntegral (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (2 : ℝ),
    (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u

private lemma integral_Ioi_sub_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hx : 2 ≤ x) (hf : IntegrableOn f (Ioi 2) volume) :
    (∫ u in Ioi (2 : ℝ), f u) - (∫ u in (2 : ℝ)..x, f u) = ∫ u in Ioi x, f u := by
  have hdisj : Disjoint (Ioc (2 : ℝ) x) (Ioi x) := Ioc_disjoint_Ioi le_rfl
  have hunion : Ioc (2 : ℝ) x ∪ Ioi x = Ioi (2 : ℝ) := Ioc_union_Ioi_eq_Ioi hx
  have hf1 : IntegrableOn f (Ioc 2 x) volume := hf.mono_set Ioc_subset_Ioi_self
  have hf2 : IntegrableOn f (Ioi x) volume := hf.mono_set (Ioi_subset_Ioi hx)
  have hadd := setIntegral_union hdisj measurableSet_Ioi hf1 hf2
  rw [hunion] at hadd
  rw [intervalIntegral.integral_of_le hx, hadd, add_sub_cancel_left]

private theorem integrableOn_and_tail_bound_abelError {z : ℂ} {θ : ℝ}
    (hθ : _root_.RHTower.zeroReSup < θ) (hzθ : θ < z.re) :
    IntegrableOn (fun u : ℝ =>
        (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (Ioi (2 : ℝ)) volume ∧
    ∃ M_z : ℝ, 0 < M_z ∧ ∀ x : ℝ, 2 ≤ x →
      ‖abelErrorIntegral z -
          ∫ u in (2 : ℝ)..x,
            (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        M_z * x ^ (θ - z.re) := by
  obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_of_zeroReSup_lt hθ
  set q : ℝ := z.re - θ with hq_def
  have hq_pos : 0 < q := by linarith only [hq_def, hzθ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cz : ℝ := ‖z‖ + 1 / Real.log 2
  have hCz_pos : 0 < Cz := add_pos_of_nonneg_of_pos (norm_nonneg _) (div_pos zero_lt_one hlog2_pos)
  set C_maj : ℝ := K_e * Cz / Real.log 2
  have hCmaj_pos : 0 < C_maj := by dsimp only [C_maj]; positivity
  have hmeas_on : ∀ T : ℝ, 2 ≤ T →
      AEStronglyMeasurable
        (fun u : ℝ => (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
        (volume.restrict (Ioi T)) := by
    intro T hT2
    have hth_m : Measurable (fun u : ℝ => (_root_.RHTower.thetaError u : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp _root_.RHTower.measurable_thetaError
    have hK_cont : ContinuousOn (_root_.RHTower.primeCpowAbelKernel z) (Ioi T) := by
      intro u hu
      have hu2 : 2 < u := lt_of_le_of_lt hT2 hu
      have hu0 : u ≠ 0 := by linarith only [hu2]
      have hlg_ne : (Real.log u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith only [hu2])).ne'
      have hc1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-z)) u :=
        Complex.continuousAt_ofReal_cpow_const u (-z) (Or.inr hu0)
      have hc2 : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) u :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0)
      exact (((continuousAt_const.mul (hc1.div hc2 hlg_ne)).sub
        (hc1.div (hc2.pow 2) (pow_ne_zero 2 hlg_ne)))).continuousWithinAt
    exact (hth_m.aestronglyMeasurable.restrict).mul
      (hK_cont.aestronglyMeasurable measurableSet_Ioi)
  have hpt_bound : ∀ u : ℝ, 2 < u →
      ‖(_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        C_maj * u ^ (-q - 1) := by
    intro u hu
    have hu2 : 2 ≤ u := hu.le
    have hu_pos : 0 < u := by linarith only [hu2]
    have hlog_ge : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two hu2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have he := htheta_err u hu2
    have hK := _root_.RHTower.norm_primeCpowAbelKernel_le z hu2
    have hlog_div : u ^ (-z.re) / Real.log u ≤ u ^ (-z.re) / Real.log 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hlog2_pos hlog_ge
    calc |_root_.RHTower.thetaError u| * ‖_root_.RHTower.primeCpowAbelKernel z u‖
        ≤ (K_e * u ^ (θ - 1)) * (Cz * (u ^ (-z.re) / Real.log 2)) :=
          mul_le_mul he (hK.trans (mul_le_mul_of_nonneg_left hlog_div hCz_pos.le))
            (norm_nonneg _) (by positivity)
      _ = C_maj * (u ^ (θ - 1) * u ^ (-z.re)) := by dsimp only [C_maj]; ring
      _ = C_maj * u ^ (-q - 1) := by
          rw [← Real.rpow_add hu_pos]; congr 2; linarith only [hq_def]
  have hint_2 : IntegrableOn (fun u : ℝ =>
      (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (Ioi (2 : ℝ)) volume := by
    have hmaj : IntegrableOn (fun u : ℝ => C_maj * u ^ (-q - 1)) (Ioi (2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith only [hq_pos]) zero_lt_two).const_mul C_maj
    refine Integrable.mono' hmaj (hmeas_on 2 le_rfl) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpt_bound u hu
  refine ⟨hint_2, C_maj / q, div_pos hCmaj_pos hq_pos, fun x hx2 => ?_⟩
  have hx_pos : 0 < x := by linarith only [hx2]
  rw [abelErrorIntegral, integral_Ioi_sub_intervalIntegral hx2 hint_2]
  have hmaj_x : IntegrableOn (fun u : ℝ => C_maj * u ^ (-q - 1)) (Ioi x) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith only [hq_pos]) hx_pos).const_mul C_maj
  have hb := norm_integral_le_of_norm_le hmaj_x (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpt_bound u (lt_of_le_of_lt hx2 hu))
  have hval : (∫ u in Ioi x, C_maj * u ^ (-q - 1)) = (C_maj / q) * x ^ (θ - z.re) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [hq_pos]) hx_pos,
      show -q - 1 + 1 = -q by ring, neg_div_neg_eq,
      show (-q : ℝ) = θ - z.re by linarith only [hq_def]]
    ring
  exact hb.trans_eq hval

/-- **`abelErrorIntegral` is holomorphic on the half-plane `{z : ℂ | zeroReSup < z.re}`:**
for fixed `u > 2`, `∂_z (primeCpowAbelKernel z u) = z · u^{-z}` with locally integrable
power-law domination right of `zeroReSup`. -/
theorem differentiableOn_abelErrorIntegral :
    DifferentiableOn ℂ abelErrorIntegral {z : ℂ | _root_.RHTower.zeroReSup < z.re} := by
  intro z₀ hz₀
  simp only [mem_setOf_eq] at hz₀
  set θ : ℝ := (_root_.RHTower.zeroReSup + z₀.re) / 2 with hθ_def
  have hθ_gt : _root_.RHTower.zeroReSup < θ := by linarith only [hθ_def, hz₀]
  have hz₀_gt_θ : θ < z₀.re := by linarith only [hθ_def, hz₀]
  set ε : ℝ := (z₀.re - θ) / 2 with hε_def
  have hε_pos : 0 < ε := by linarith only [hε_def, hz₀_gt_θ]
  obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_of_zeroReSup_lt hθ_gt
  obtain ⟨hint_z0, _⟩ := integrableOn_and_tail_bound_abelError hθ_gt hz₀_gt_θ
  let F : ℂ → ℝ → ℂ := fun w u =>
    (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel w u
  let F' : ℂ → ℝ → ℂ := fun w u =>
    (_root_.RHTower.thetaError u : ℂ) * (w * (u : ℂ) ^ (-w))
  set C_dom : ℝ := K_e * (‖z₀‖ + ε)
  let bound : ℝ → ℝ := fun u => C_dom * u ^ (-ε - 1)
  have hbound_int : Integrable bound (volume.restrict (Ioi (2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith only [hε_pos]) zero_lt_two).const_mul C_dom
  have hF_meas : ∀ᶠ w : ℂ in 𝓝 z₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi (2 : ℝ))) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hε_pos] with w hw
    have hw_re : θ < w.re := by
      have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ := by simpa using Complex.abs_re_le_norm (w - z₀)
      have h2 : ‖w - z₀‖ < ε := by rwa [← Complex.dist_eq, ← Metric.mem_ball]
      have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
      linarith only [h3.1, hε_def, hz₀_gt_θ]
    exact (integrableOn_and_tail_bound_abelError hθ_gt hw_re).1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi (2 : ℝ))) := by
    have hth_m : Measurable (fun u : ℝ => (_root_.RHTower.thetaError u : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp _root_.RHTower.measurable_thetaError
    have hc : ContinuousOn (fun u : ℝ => z₀ * (u : ℂ) ^ (-z₀)) (Ioi (2 : ℝ)) := fun u hu =>
      (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const u (-z₀)
        (Or.inr (by have hu' : 2 < u := hu; linarith only [hu'])))).continuousWithinAt
    exact (hth_m.aestronglyMeasurable.restrict).mul (hc.aestronglyMeasurable measurableSet_Ioi)
  have hdom : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi (2 : ℝ))), ∀ w ∈ Metric.ball z₀ ε,
      ‖F' w u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    have hu2 : 2 < u := hu
    have hu_pos : 0 < u := by linarith only [hu2]
    have hw_dist : ‖w - z₀‖ < ε := by rwa [← Complex.dist_eq, ← Metric.mem_ball]
    have hw_norm : ‖w‖ ≤ ‖z₀‖ + ε := by
      have h := norm_add_le z₀ (w - z₀)
      rw [add_sub_cancel] at h
      linarith only [h, hw_dist]
    have hw_re : θ + ε ≤ w.re := by
      have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ := by simpa using Complex.abs_re_le_norm (w - z₀)
      have h3 := abs_lt.mp (lt_of_le_of_lt h1 hw_dist)
      linarith only [h3.1, hε_def]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.neg_re]
    have he := htheta_err u hu2.le
    have hrp : u ^ (-w.re) ≤ u ^ (-(θ + ε)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hu2]) (by linarith only [hw_re])
    calc |_root_.RHTower.thetaError u| * (‖w‖ * u ^ (-w.re))
        ≤ (K_e * u ^ (θ - 1)) * ((‖z₀‖ + ε) * u ^ (-(θ + ε))) :=
          mul_le_mul he (mul_le_mul hw_norm hrp (Real.rpow_nonneg hu_pos.le _) (by positivity))
            (by positivity) (by positivity)
      _ = C_dom * (u ^ (θ - 1) * u ^ (-(θ + ε))) := by dsimp only [C_dom]; ring
      _ = C_dom * u ^ (-ε - 1) := by rw [← Real.rpow_add hu_pos]; congr 2; ring
  have hderiv : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi (2 : ℝ))), ∀ w ∈ Metric.ball z₀ ε,
      HasDerivAt (fun y : ℂ => F y u) (F' w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w _
    have hu2 : 2 < u := hu
    have hu_pos : 0 < u := by linarith only [hu2]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    set L : ℝ := Real.log u
    have hL_pos : 0 < L := Real.log_pos (by linarith only [hu2])
    have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
    have hcpow_eq : ∀ y : ℂ, (u : ℂ) ^ (-y) = Complex.exp (-(L : ℂ) * y) := by
      intro y
      rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu_pos.le]
      congr 1; dsimp only [L]; ring
    have hK_eq : (fun y : ℂ => _root_.RHTower.primeCpowAbelKernel y u) =
        fun y : ℂ => ((-y * (L : ℂ)⁻¹ - ((L : ℂ) ^ 2)⁻¹) * Complex.exp (-(L : ℂ) * y)) := by
      ext y
      rw [_root_.RHTower.primeCpowAbelKernel, hcpow_eq y]
      dsimp only [L]; field_simp [hLc_ne]
    have hd_lin : HasDerivAt (fun y : ℂ => -y * (L : ℂ)⁻¹ - ((L : ℂ) ^ 2)⁻¹) (-(L : ℂ)⁻¹) w := by
      have h1 : HasDerivAt (fun y : ℂ => -y * (L : ℂ)⁻¹) (-(1 : ℂ) * (L : ℂ)⁻¹) w :=
        ((hasDerivAt_id w).neg).mul_const (L : ℂ)⁻¹
      exact (h1.sub_const (((L : ℂ) ^ 2)⁻¹)).congr_deriv (by ring)
    have hd_exp : HasDerivAt (fun y : ℂ => Complex.exp (-(L : ℂ) * y))
        (Complex.exp (-(L : ℂ) * w) * (-(L : ℂ))) w := by
      have h1 : HasDerivAt (fun y : ℂ => -(L : ℂ) * y) (-(L : ℂ)) w :=
        ((hasDerivAt_id w).const_mul (-(L : ℂ))).congr_deriv (mul_one _)
      exact h1.cexp
    have hd_K : HasDerivAt (fun y : ℂ => _root_.RHTower.primeCpowAbelKernel y u)
        (w * (u : ℂ) ^ (-w)) w := by
      rw [hK_eq]
      refine (hd_lin.mul hd_exp).congr_deriv ?_
      rw [hcpow_eq w]; field_simp [hLc_ne]; ring
    exact hd_K.const_mul (_root_.RHTower.thetaError u : ℂ)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hε_pos) hF_meas hint_z0 hF'_meas hdom hbound_int hderiv
  exact hmain.2.differentiableAt.differentiableWithinAt

/-- **Strict positivity `(abelErrorIntegral 4).re ≥ 25 / 336 > 0`:** at `z = 4`,
`smoothPrimeSum 4 x ≥ 1 / (8 log 2) > 5 / 28` while `∑_{p ≤ x} p^{-4} ≤ 1/16 + ∫_2^x u^{-4} du ≤ 5/48`. -/
theorem abelErrorIntegral_four_re_pos :
    (25 / 336 : ℝ) ≤ (abelErrorIntegral 4).re := by
  have hΘ_lt3 : _root_.RHTower.zeroReSup < 3 :=
    lt_of_le_of_lt _root_.RHTower.zeroReSup_le_one (by norm_num)
  obtain ⟨hint_4, M₄, hM4_pos, htail_4⟩ :=
    integrableOn_and_tail_bound_abelError (z := (4 : ℂ)) hΘ_lt3 (by simp; norm_num)
  obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_of_zeroReSup_lt hΘ_lt3
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hsm4_2 : (smoothPrimeSum 4 2).re = 1 / (8 * Real.log 2) := by
    have hth2 : Chebyshev.theta 2 = Real.log 2 := by
      rw [Chebyshev.theta, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      have hf : (Finset.Ioc 0 2).filter Nat.Prime = {2} := by decide
      rw [hf, Finset.sum_singleton]; norm_num
    unfold smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
      _root_.RHTower.primeCpowAbelPrimitive _root_.RHTower.primeCpowLogSqIntegral
    rw [intervalIntegral.integral_same, mul_zero, add_zero, hth2]
    have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    have hc4 : (2 : ℂ) ^ (-(4 : ℂ)) = ((1 / 16 : ℝ) : ℂ) := by
      rw [← h2c, show (-(4 : ℂ)) = ((-4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two]
      congr 1; norm_num
    have hc3 : (2 : ℂ) ^ ((1 : ℂ) - 4) = ((1 / 8 : ℝ) : ℂ) := by
      rw [← h2c, show ((1 : ℂ) - 4) = ((-3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two]
      congr 1; norm_num
    have hlg2_ne : (Real.log 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
    rw [h2c, hc4, hc3]
    have hcomb : (((1 / 16 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) / ((1 - (4 : ℂ)) * (Real.log 2 : ℂ)) -
        ((1 / 16 : ℝ) : ℂ) / (Real.log 2 : ℂ) * (Real.log 2 : ℂ) -
        (4 : ℂ) / (1 - (4 : ℂ)) * (((1 / 8 : ℝ) : ℂ) / (Real.log 2 : ℂ))) =
        (((1 / (8 * Real.log 2) : ℝ)) : ℂ) := by
      push_cast; field_simp [hlg2_ne]; ring
    rw [hcomb, Complex.ofReal_re]
  have hstep_lower : ∀ N : ℕ, 2 ≤ N →
      (25 / 336 : ℝ) - (K_e * (xseq N) ^ (-1 : ℝ) + M₄ * (xseq N) ^ (-1 : ℝ)) ≤
        (abelErrorIntegral 4).re := by
    intro N hN2
    set xN : ℝ := xseq N
    have hxN_ge4 : (4 : ℝ) ≤ xN := by dsimp only [xN, xseq]; exact_mod_cast (by omega : 4 ≤ N + 2)
    have hxN_2 : 2 ≤ xN := by linarith only [hxN_ge4]
    have hxN_pos : 0 < xN := by linarith only [hxN_ge4]
    have hsm_ge : 5 / 28 ≤ (smoothPrimeSum 4 xN).re := by
      have hsub := smoothPrimeSum_sub_eq_integral' (s := (4 : ℂ)) (by norm_num) le_rfl hxN_2
      have hre_int : 0 ≤ (∫ u in (2 : ℝ)..xN, (u : ℂ) ^ (-(4 : ℂ)) / (Real.log u : ℂ)).re := by
        have hc : (∫ u in (2 : ℝ)..xN, (u : ℂ) ^ (-(4 : ℂ)) / (Real.log u : ℂ)) =
            ((∫ u in (2 : ℝ)..xN, u ^ (-4 : ℝ) / Real.log u : ℝ) : ℂ) := by
          rw [← intervalIntegral.integral_ofReal]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le hxN_2] at hu
          have hu_pos : 0 < u := by linarith only [hu.1]
          rw [Complex.ofReal_div, Complex.ofReal_cpow hu_pos.le]; norm_num
        rw [hc, Complex.ofReal_re]
        exact intervalIntegral.integral_nonneg hxN_2 fun u hu =>
          div_nonneg (Real.rpow_nonneg (by linarith only [hu.1]) _)
            (Real.log_pos (by linarith only [hu.1])).le
      have hre_sub := congrArg Complex.re hsub
      rw [Complex.sub_re, hsm4_2] at hre_sub
      have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlg2_lt : Real.log 2 ≤ 7 / 10 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      have h528 : (5 / 28 : ℝ) ≤ 1 / (8 * Real.log 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith only [hlg2_lt]
      linarith only [hre_sub, hre_int, h528]
    have hpr_le : (((2 : ℂ) ^ (-(4 : ℂ)) + _root_.RHTower.primeCpowSumIoc 4 xN)).re ≤ 5 / 48 := by
      have hc2 : ((2 : ℂ) ^ (-(4 : ℂ))).re = 1 / 16 := by
        have h : (2 : ℂ) ^ (-(4 : ℂ)) = (1 / 16 : ℂ) := by
          have h0 := (Complex.ofReal_cpow zero_le_two (-4 : ℝ)).symm
          norm_num at h0; exact h0
        rw [h]; norm_num
      have hsum_re : (_root_.RHTower.primeCpowSumIoc 4 xN).re ≤ 1 / 24 := by
        rw [_root_.RHTower.primeCpowSumIoc, show ⌊xN⌋₊ = N + 2 by dsimp only [xN, xseq]; exact Nat.floor_natCast _]
        have hre_eq : (∑ k ∈ Finset.Ioc 2 (N + 2), (if k.Prime then (k : ℂ) ^ (-(4 : ℂ)) else 0)).re =
            ∑ k ∈ Finset.Ioc 2 (N + 2), (if k.Prime then (k : ℝ) ^ (-4 : ℝ) else 0) := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          by_cases hp : k.Prime
          · rw [if_pos hp, if_pos hp]
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            rw [← Complex.ofReal_natCast, show (-(4 : ℂ)) = ((-4 : ℝ) : ℂ) by norm_num,
              ← Complex.ofReal_cpow hk_nn, Complex.ofReal_re]
          · simp [hp]
        rw [hre_eq]
        have hstep_k : ∀ k ∈ Finset.Ioc 2 (N + 2),
            (if k.Prime then (k : ℝ) ^ (-4 : ℝ) else 0) ≤
              ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), u ^ (-4 : ℝ) := by
          intro k hk
          have hk3 : 3 ≤ k := (Finset.mem_Ioc.mp hk).1
          have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
          have hle_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
          have hint : IntervalIntegrable (fun u : ℝ => u ^ (-4 : ℝ)) volume ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hk1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_k
          have hm := intervalIntegral.integral_mono_on hle_k
            (intervalIntegrable_const (c := (k : ℝ) ^ (-4 : ℝ))) hint fun u hu =>
              Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hu.1) hu.2 (by norm_num)
          rw [intervalIntegral.integral_const,
            show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring,
            one_smul] at hm
          split_ifs
          · exact hm
          · exact (Real.rpow_nonneg (Nat.cast_nonneg k) _).trans hm
        have hadj : ∀ m : ℕ, 2 ≤ m →
            (∑ k ∈ Finset.Ioc 2 m, ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), u ^ (-4 : ℝ)) =
              ∫ u in (2 : ℝ)..(m : ℝ), u ^ (-4 : ℝ) := by
          intro m hm2
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm2
          induction d with
          | zero => simp
          | succ d ih =>
            rw [show 2 + (d + 1) = (2 + d) + 1 by omega,
              Finset.sum_Ioc_succ_top (by omega : 2 ≤ 2 + d), ih (by omega)]
            have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-4 : ℝ)) volume 2 ((2 + d : ℕ) : ℝ) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
                (by exact_mod_cast (by omega : 2 ≤ 2 + d))
            have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-4 : ℝ)) volume
                ((2 + d : ℕ) : ℝ) (((2 + d) + 1 : ℕ) : ℝ) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by have : (2 : ℝ) ≤ ((2 + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 + d)
                           linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
                (by exact_mod_cast (by omega : 2 + d ≤ 2 + d + 1))
            rw [show (2 + d + 1 - 1 : ℕ) = 2 + d by omega]
            exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hint_val : (∫ u in (2 : ℝ)..((N + 2 : ℕ) : ℝ), u ^ (-4 : ℝ)) ≤ 1 / 24 := by
          have hint : IntervalIntegrable (fun u : ℝ => u ^ ((-3 : ℝ) - 1)) volume 2 xN :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hxN_2
          have hd : ∀ u ∈ Set.uIcc 2 xN,
              HasDerivAt (fun y : ℝ => y ^ (-3 : ℝ) / (-3 : ℝ)) (u ^ ((-3 : ℝ) - 1)) u := by
            intro u hu; rw [Set.uIcc_of_le hxN_2] at hu
            have hu0 : 0 < u := by linarith only [hu.1]
            exact ((Real.hasDerivAt_rpow_const (p := -3) (Or.inl hu0.ne')).div_const (-3)).congr_deriv
              (mul_div_cancel_left₀ _ (by norm_num))
          change (∫ u in (2 : ℝ)..xN, u ^ (-4 : ℝ)) ≤ 1 / 24
          rw [show (-4 : ℝ) = (-3 : ℝ) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
          have hxN_neg : xN ^ (-3 : ℝ) / (-3 : ℝ) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hxN_pos.le _) (by norm_num)
          have h2_val : (2 : ℝ) ^ (-3 : ℝ) / (-3 : ℝ) = -(1 / 24) := by norm_num
          linarith only [hxN_neg, h2_val]
        exact (Finset.sum_le_sum hstep_k).trans ((hadj (N + 2) (by omega)).le.trans hint_val)
      rw [Complex.add_re, hc2]; linarith only [hsum_re]
    have habel := _root_.RHTower.primeCpowSumIoc_sub_main (s := (4 : ℂ)) (by norm_num) (by norm_num) hxN_2
    have hid : ((2 : ℂ) ^ (-(4 : ℂ)) + _root_.RHTower.primeCpowSumIoc 4 xN) - smoothPrimeSum 4 xN =
        _root_.RHTower.primeCpowAbelPrimitive 4 xN * (_root_.RHTower.thetaError xN : ℂ) -
          ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel 4 u := by
      unfold smoothPrimeSum; linear_combination habel
    have hprim_norm : ‖_root_.RHTower.primeCpowAbelPrimitive 4 xN * (_root_.RHTower.thetaError xN : ℂ)‖ ≤
        K_e * xN ^ (-1 : ℝ) := by
      have hlog_ge1 : 1 ≤ Real.log xN := by
        have hexp4 : Real.exp 1 ≤ xN := by have := Real.exp_one_lt_d9; linarith only [this, hxN_ge4]
        have h := Real.log_le_log (Real.exp_pos 1) hexp4
        rwa [Real.log_exp] at h
      rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive (by linarith only [hxN_ge4] : 1 < xN),
        Complex.norm_real, Real.norm_eq_abs, show (1 - (4 : ℂ).re) = -3 by norm_num]
      calc xN ^ (-3 : ℝ) / Real.log xN * |_root_.RHTower.thetaError xN|
          ≤ xN ^ (-3 : ℝ) * (K_e * xN ^ ((3 : ℝ) - 1)) :=
            mul_le_mul (div_le_self (Real.rpow_nonneg hxN_pos.le _) hlog_ge1)
              (htheta_err xN hxN_2) (abs_nonneg _) (by positivity)
        _ = K_e * xN ^ (-1 : ℝ) := by
            rw [show K_e * xN ^ ((3 : ℝ) - 1) = K_e * xN ^ (2 : ℝ) by norm_num,
              mul_left_comm, ← Real.rpow_add hxN_pos]; norm_num
    have htail_re : |(abelErrorIntegral 4 -
        ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel 4 u).re| ≤ M₄ * xN ^ (-1 : ℝ) := by
      have ht := htail_4 xN hxN_2
      rw [show (3 : ℝ) - (4 : ℂ).re = -1 by norm_num] at ht
      exact (Complex.abs_re_le_norm _).trans ht
    have hprim_re : |(_root_.RHTower.primeCpowAbelPrimitive 4 xN *
        (_root_.RHTower.thetaError xN : ℂ)).re| ≤ K_e * xN ^ (-1 : ℝ) :=
      (Complex.abs_re_le_norm _).trans hprim_norm
    have hid_re := congrArg Complex.re hid
    simp only [Complex.sub_re] at hid_re
    have htail_low := (abs_le.mp htail_re).1
    have hprim_low := (abs_le.mp hprim_re).1
    rw [Complex.sub_re] at htail_low
    linarith only [hsm_ge, hpr_le, hid_re, htail_low, hprim_low]
  have hlim_lhs : Tendsto (fun N : ℕ =>
      (25 / 336 : ℝ) - (K_e * (xseq N) ^ (-1 : ℝ) + M₄ * (xseq N) ^ (-1 : ℝ))) atTop
      (𝓝 (25 / 336 : ℝ)) := by
    have h0 : Tendsto (fun N : ℕ => (xseq N) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp hx_top
    have hsum0 : Tendsto (fun N : ℕ => K_e * (xseq N) ^ (-1 : ℝ) + M₄ * (xseq N) ^ (-1 : ℝ))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (h0.const_mul K_e).add (h0.const_mul M₄)
    simpa only [sub_zero] using tendsto_const_nhds.sub hsum0
  exact le_of_tendsto hlim_lhs (by filter_upwards [eventually_ge_atTop 2] with N hN; exact hstep_lower N hN)

/-- When `zeroReSup < 2σ` (`σ < 1 / 2`), `smoothMassRealC 0 σ (N + 2) - bornMass σ N` converges
to `(abelErrorIntegral (2σ)).re`. -/
private theorem tendsto_smoothMass_sub_bornMass_abelError {σ : ℝ}
    (hσ1 : σ < 1 / 2) (h2σ : _root_.RHTower.zeroReSup < 2 * σ) :
    Tendsto (fun N : ℕ => smoothMassRealC 0 σ ((N + 2 : ℕ) : ℝ) - bornMass σ N)
      atTop (𝓝 ((abelErrorIntegral ((2 * σ : ℝ) : ℂ)).re)) := by
  have hσ0 : 0 < σ := by
    have := _root_.RHTower.half_le_zeroReSup
    linarith only [this, h2σ]
  set θ : ℝ := (_root_.RHTower.zeroReSup + 2 * σ) / 2 with hθ_def
  have hθ_gt : _root_.RHTower.zeroReSup < θ := by linarith only [hθ_def, h2σ]
  have h2σ_gt_θ : θ < (((2 * σ : ℝ) : ℂ)).re := by simp; linarith only [hθ_def, h2σ]
  obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_of_zeroReSup_lt hθ_gt
  obtain ⟨_, M_s, hMs_pos, htail_s⟩ := integrableOn_and_tail_bound_abelError hθ_gt h2σ_gt_θ
  set q : ℝ := 2 * σ - θ with hq_def
  have hq_pos : 0 < q := by linarith only [hq_def, hθ_def, h2σ]
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hmaj : Tendsto (fun N : ℕ => (K_e + M_s) * (xseq N) ^ (-q)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hq_pos).comp hx_top).const_mul (K_e + M_s)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop 2] with N _
  set xN : ℝ := xseq N
  have hxN_ge4 : (4 : ℝ) ≤ xN := by dsimp only [xN, xseq]; exact_mod_cast (by omega : 4 ≤ N + 2)
  have hxN_2 : 2 ≤ xN := by linarith only [hxN_ge4]
  have hxN_pos : 0 < xN := by linarith only [hxN_ge4]
  have hlog_ge1 : 1 ≤ Real.log xN := by
    have hexp4 : Real.exp 1 ≤ xN := by have := Real.exp_one_lt_d9; linarith only [this, hxN_ge4]
    have h := Real.log_le_log (Real.exp_pos 1) hexp4
    rwa [Real.log_exp] at h
  obtain ⟨_, hid0⟩ := primeSum_sub_smoothPrimeSum_eq_abel (t := 0) 0 (N := N) hσ0 hσ1
  have hsm_c : smoothPrimeSum ((2 * σ : ℝ) : ℂ) xN = (smoothMassRealC 0 σ xN : ℂ) := by
    have h := ofReal_smoothMassRealC 0 hσ1 hxN_2
    simpa only [Complex.ofReal_zero, add_zero] using h.symm
  rw [hsm_c] at hid0
  have hid_re := congrArg Complex.re hid0
  simp only [Complex.sub_re, Complex.ofReal_re] at hid_re
  have hdiff_eq : (smoothMassRealC 0 σ xN - bornMass σ N) -
      (abelErrorIntegral ((2 * σ : ℝ) : ℂ)).re =
      -((_root_.RHTower.primeCpowAbelPrimitive ((2 * σ : ℝ) : ℂ) xN *
          (_root_.RHTower.thetaError xN : ℂ)).re) -
        ((abelErrorIntegral ((2 * σ : ℝ) : ℂ) -
          ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
            _root_.RHTower.primeCpowAbelKernel ((2 * σ : ℝ) : ℂ) u).re) := by
    rw [Complex.sub_re]; linarith only [hid_re]
  rw [Real.norm_eq_abs, hdiff_eq]
  have hprim_b : |(_root_.RHTower.primeCpowAbelPrimitive ((2 * σ : ℝ) : ℂ) xN *
      (_root_.RHTower.thetaError xN : ℂ)).re| ≤ K_e * xN ^ (-q) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive (by linarith only [hxN_ge4] : 1 < xN),
      Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    calc xN ^ (1 - 2 * σ) / Real.log xN * |_root_.RHTower.thetaError xN|
        ≤ xN ^ (1 - 2 * σ) * (K_e * xN ^ (θ - 1)) :=
          mul_le_mul (div_le_self (Real.rpow_nonneg hxN_pos.le _) hlog_ge1)
            (htheta_err xN hxN_2) (abs_nonneg _) (by positivity)
      _ = K_e * (xN ^ (1 - 2 * σ) * xN ^ (θ - 1)) := by ring
      _ = K_e * xN ^ (-q) := by
          rw [← Real.rpow_add hxN_pos]; congr 2; linarith only [hq_def]
  have htail_b : |(abelErrorIntegral ((2 * σ : ℝ) : ℂ) -
      ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
        _root_.RHTower.primeCpowAbelKernel ((2 * σ : ℝ) : ℂ) u).re| ≤ M_s * xN ^ (-q) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have ht := htail_s xN hxN_2
    rwa [Complex.ofReal_re, show θ - 2 * σ = -q by linarith only [hq_def]] at ht
  calc |-((_root_.RHTower.primeCpowAbelPrimitive ((2 * σ : ℝ) : ℂ) xN *
            (_root_.RHTower.thetaError xN : ℂ)).re) -
          (abelErrorIntegral ((2 * σ : ℝ) : ℂ) -
            ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel ((2 * σ : ℝ) : ℂ) u).re|
      ≤ |(_root_.RHTower.primeCpowAbelPrimitive ((2 * σ : ℝ) : ℂ) xN *
            (_root_.RHTower.thetaError xN : ℂ)).re| +
          |(abelErrorIntegral ((2 * σ : ℝ) : ℂ) -
            ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel ((2 * σ : ℝ) : ℂ) u).re| := by
        have h := abs_add_le (-((_root_.RHTower.primeCpowAbelPrimitive ((2 * σ : ℝ) : ℂ) xN *
            (_root_.RHTower.thetaError xN : ℂ)).re))
          (-((abelErrorIntegral ((2 * σ : ℝ) : ℂ) -
            ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel ((2 * σ : ℝ) : ℂ) u).re))
        rw [abs_neg, abs_neg] at h
        simpa only [sub_eq_add_neg] using h
    _ ≤ K_e * xN ^ (-q) + M_s * xN ^ (-q) := add_le_add hprim_b htail_b
    _ = (K_e + M_s) * xN ^ (-q) := by ring

/-- Pointwise divergence lemma at any `σ ∈ [1 / 3, 1 / 2)` with `zeroReSup < 2σ` and
`(abelErrorIntegral (2σ)).re ≠ 0`: `(N + 2)^α · ‖bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N‖`
is unbounded for every `t ≠ 0`, `k₀ ≠ 0`, and `α ∈ (σ, 1 / 2)`. -/
theorem unshifted_smoothBornCoefficient_diverges_of_abelErrorIntegral_ne_zero
    {σ : ℝ} (hσ_third : 1 / 3 ≤ σ) (hσ1 : σ < 1 / 2)
    (h2σ : _root_.RHTower.zeroReSup < 2 * σ)
    (hne : (abelErrorIntegral ((2 * σ : ℝ) : ℂ)).re ≠ 0)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α : ℝ} (hα_lo : σ < α) (hα_hi : α < 1 / 2)
    {c : ℝ} (hc : 0 < c) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ j : ℕ,
        c < ((φ j + 2 : ℕ) : ℝ) ^ α *
          ‖bornCoefficient σ t k₀ (φ j) - smoothBornCoefficient σ t k₀ (φ j)‖ := by
  have hσ0 : 0 < σ := by linarith only [hσ_third]
  have hfreq : ∃ᶠ n : ℕ in atTop,
      c < ((n + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k₀ n - smoothBornCoefficient σ t k₀ n‖ := by
    by_contra hnot_freq
    rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
    obtain ⟨N₀, hN₀⟩ := hnot_freq
    have herr : ∀ n : ℕ, N₀ ≤ n →
        ‖bornCoefficient σ t k₀ n - renormSmoothBornCoefficient 0 0 σ t k₀ n‖ ≤
          c * ((n + 2 : ℕ) : ℝ) ^ (-α) := by
      intro n hn
      rw [renormSmoothBornCoefficient_zero]
      have hle : ((n + 2 : ℕ) : ℝ) ^ α *
          ‖bornCoefficient σ t k₀ n - smoothBornCoefficient σ t k₀ n‖ ≤ c :=
        not_lt.mp (hN₀ n hn)
      set xn : ℝ := ((n + 2 : ℕ) : ℝ)
      have hxn_pos : 0 < xn := by dsimp only [xn]; positivity
      have hm := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hxn_pos.le (-α))
      have h1 : xn ^ (-α) *
          (xn ^ α * ‖bornCoefficient σ t k₀ n - smoothBornCoefficient σ t k₀ n‖) =
          ‖bornCoefficient σ t k₀ n - smoothBornCoefficient σ t k₀ n‖ := by
        rw [← mul_assoc, ← Real.rpow_add hxn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [h1, mul_comm] at hm
      exact hm
    set β : ℝ := (σ + α) / 2 with hβ_def
    have hα0 : 0 < α := lt_trans hσ0 hα_lo
    have hβ0 : 0 < β := by linarith only [hβ_def, hσ0, hα0]
    have hβα : β < α := by linarith only [hβ_def, hα_lo]
    have hβ_gt_a : 1 - 2 * σ < β := by linarith only [hβ_def, hσ_third, hα_lo]
    have hβ_half : β < 1 / 2 := lt_trans hβα hα_hi
    obtain ⟨M₂, C_HM, hC_HM, hmass_diff⟩ :=
      renorm_smoothMass_sub_bornMass_bound_of_mode_error 0 0 hσ0 hσ1 ht hk₀
        hα0 hβ0 hβα hβ_half hc herr
    have hlim_zero : Tendsto (fun m : ℕ =>
        smoothMassRealC 0 σ ((m + 2 : ℕ) : ℝ) - bornMass σ m) atTop (𝓝 0) := by
      have hpow_neg : 0 < β - (1 - 2 * σ) := by linarith only [hβ_gt_a]
      let xseq : ℕ → ℝ := fun m => ((m + 2 : ℕ) : ℝ)
      have hx_top : Tendsto xseq atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      have hmaj : Tendsto (fun m : ℕ => C_HM * (xseq m) ^ (-(β - (1 - 2 * σ)))) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          ((tendsto_rpow_neg_atTop hpow_neg).comp hx_top).const_mul C_HM
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [eventually_ge_atTop (max M₂ 2)] with m hm
      have hm_M2 : M₂ ≤ m := le_trans (le_max_left _ _) hm
      have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
      have hlog_ge1 : 1 ≤ Real.log (xseq m) := by
        have h4 : (4 : ℝ) ≤ xseq m := by dsimp only [xseq]; exact_mod_cast (by omega : 4 ≤ m + 2)
        have hexp4 : Real.exp 1 ≤ xseq m := by have := Real.exp_one_lt_d9; linarith only [this, h4]
        have h := Real.log_le_log (Real.exp_pos 1) hexp4
        rwa [Real.log_exp] at h
      rw [Real.norm_eq_abs, show -(β - (1 - 2 * σ)) = 1 - 2 * σ - β by ring]
      exact (hmass_diff m hm_M2).trans
        (div_le_self (mul_nonneg hC_HM.le (Real.rpow_nonneg (Nat.cast_nonneg (m + 2)) _)) hlog_ge1)
    have hlim_abel := tendsto_smoothMass_sub_bornMass_abelError hσ1 h2σ
    exact hne (tendsto_nhds_unique hlim_abel hlim_zero)
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨φ, hφ_mono.tendsto_atTop, hφ⟩

private theorem analyticOnNhd_abelErrorIntegral_realSlice :
    AnalyticOnNhd ℝ (fun σ : ℝ => (abelErrorIntegral (((2 * σ : ℝ) : ℂ))).re)
      (Ioi (_root_.RHTower.zeroReSup / 2)) := by
  have hopen : IsOpen {z : ℂ | _root_.RHTower.zeroReSup < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hF_ana : AnalyticOnNhd ℂ abelErrorIntegral {z : ℂ | _root_.RHTower.zeroReSup < z.re} :=
    differentiableOn_abelErrorIntegral.analyticOnNhd hopen
  let g : ℝ → ℂ := fun x => ((2 * x : ℝ) : ℂ)
  intro σ hσ
  have hσ_gt : _root_.RHTower.zeroReSup / 2 < σ := hσ
  have hz_mem : g σ ∈ {z : ℂ | _root_.RHTower.zeroReSup < z.re} := by
    dsimp only [g]; simp only [mem_setOf_eq, Complex.ofReal_re]; linarith only [hσ_gt]
  have h1 : AnalyticAt ℝ g σ := by
    have hlin : g = fun x : ℝ => ((2 : ℝ) • Complex.ofRealCLM) x := by
      ext x; simp [g, Complex.real_smul]
    rw [hlin]; exact ContinuousLinearMap.analyticAt _ _
  have h2 : AnalyticAt ℝ abelErrorIntegral (g σ) := (hF_ana (g σ) hz_mem).restrictScalars
  exact (Complex.reCLM.analyticAt ((abelErrorIntegral ∘ g) σ)).comp (h2.comp h1)

/-- **Unconditional cofinite divergence of unshifted `smoothBornCoefficient` on
`(139989 / 320000, 1 / 2)` (even when `riemannZeta (σ + i t) ≠ 0`):**
for every compact `[a, b] ⊂ (139989 / 320000, 1 / 2)`, at most finitely many `σ ∈ [a, b]` have
`(abelErrorIntegral (2σ)).re = 0`, and at every remaining `σ ∈ [a, b]` (`1 / 3 < 139989 / 320000 < σ`),
every `t ≠ 0` (including `0 < |t| ≤ 184`, where `riemannZeta (σ + i t) ≠ 0` unconditionally),
every `k₀ ≠ 0`, every `α ∈ (σ, 1 / 2)`, and every `c > 0`, `(N + 2)^α · ‖bornCoefficient σ t k₀ N -
smoothBornCoefficient σ t k₀ N‖` exceeds `c` along an unbounded cutoff sequence. -/
theorem unshifted_smoothBornCoefficient_cofinite_divergence_above_stage1_half
    {a b : ℝ} (ha : 139989 / 320000 < a) (_hab : a ≤ b) (hb : b < 1 / 2) :
    (Icc a b ∩ (fun σ : ℝ => (abelErrorIntegral (((2 * σ : ℝ) : ℂ))).re) ⁻¹' {0}).Finite ∧
    ∀ σ ∈ Icc a b, (abelErrorIntegral (((2 * σ : ℝ) : ℂ))).re ≠ 0 →
      (∀ t : ℝ, t ≠ 0 → |t| ≤ 184 → riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
      ∀ {t : ℝ}, t ≠ 0 → ∀ {k₀ : ℤ}, k₀ ≠ 0 →
        ∀ {α : ℝ}, σ < α → α < 1 / 2 → ∀ {c : ℝ}, 0 < c →
          ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
            ∀ j : ℕ,
              c < ((φ j + 2 : ℕ) : ℝ) ^ α *
                ‖bornCoefficient σ t k₀ (φ j) - smoothBornCoefficient σ t k₀ (φ j)‖ := by
  have hΘ : _root_.RHTower.zeroReSup ≤ 139989 / 160000 := zeroReSup_le_stage1_vertex
  have hsub : Icc a b ⊆ Ioi (_root_.RHTower.zeroReSup / 2) := fun σ hσ => by
    change _root_.RHTower.zeroReSup / 2 < σ
    linarith only [hΘ, ha, hσ.1]
  have hx0_mem : (2 : ℝ) ∈ Ioi (_root_.RHTower.zeroReSup / 2) := by
    change _root_.RHTower.zeroReSup / 2 < 2
    linarith only [hΘ]
  have hfx0_ne : (abelErrorIntegral (((2 * (2 : ℝ) : ℝ) : ℂ))).re ≠ 0 := by
    have hpos := abelErrorIntegral_four_re_pos
    have h4 : (((2 * (2 : ℝ) : ℝ) : ℂ)) = (4 : ℂ) := by push_cast; norm_num
    rw [h4]; linarith only [hpos]
  have hfin := finite_zeros_of_analyticOnNhd isPreconnected_Ioi
    analyticOnNhd_abelErrorIntegral_realSlice hx0_mem hfx0_ne isCompact_Icc hsub
  refine ⟨hfin, fun σ hσ hne => ⟨?_, ?_⟩⟩
  · intro t _ ht184
    have hσ0 : 0 < σ := by linarith only [ha, hσ.1]
    have hσ1 : σ < 1 / 2 := lt_of_le_of_lt hσ.2 hb
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    exact (GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
      (by rw [hre]; exact hσ0) (by rw [hre]; linarith only [hσ1]) (by rw [hre]; exact hσ1.ne)
      (by rw [him]; exact ht184)).1
  · intro t ht k₀ hk₀ α hα_lo hα_hi c hc
    exact unshifted_smoothBornCoefficient_diverges_of_abelErrorIntegral_ne_zero
      (by linarith only [ha, hσ.1]) (lt_of_le_of_lt hσ.2 hb)
      (by linarith only [hΘ, ha, hσ.1]) hne ht hk₀ hα_lo hα_hi hc

/-- **Under `RiemannHypothesis`, `σ = 1 / 3` is the sharp phase-transition boundary for unshifted
`smoothBornCoefficient`:** on every compact `[a, b] ⊂ [1 / 3, 1 / 2)`, outside at most finitely
many roots of `(abelErrorIntegral (2σ)).re`, `(N + 2)^α · ‖bornCoefficient σ t k₀ N -
smoothBornCoefficient σ t k₀ N‖` is unbounded for all `t ≠ 0`, `k₀ ≠ 0`, and `α ∈ (σ, 1 / 2)`. -/
theorem rh_unshifted_smoothBornCoefficient_cofinite_divergence_above_one_third
    (hRH : RiemannHypothesis) {a b : ℝ} (ha : 1 / 3 ≤ a) (_hab : a ≤ b) (hb : b < 1 / 2) :
    (Icc a b ∩ (fun σ : ℝ => (abelErrorIntegral (((2 * σ : ℝ) : ℂ))).re) ⁻¹' {0}).Finite ∧
    ∀ σ ∈ Icc a b, (abelErrorIntegral (((2 * σ : ℝ) : ℂ))).re ≠ 0 →
      ∀ {t : ℝ}, t ≠ 0 → ∀ {k₀ : ℤ}, k₀ ≠ 0 →
        ∀ {α : ℝ}, σ < α → α < 1 / 2 → ∀ {c : ℝ}, 0 < c →
          ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
            ∀ j : ℕ,
              c < ((φ j + 2 : ℕ) : ℝ) ^ α *
                ‖bornCoefficient σ t k₀ (φ j) - smoothBornCoefficient σ t k₀ (φ j)‖ := by
  have hΘ_le : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
    refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun q => ?_
    have hζ := _root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q
    have htriv : ¬∃ n : ℕ, (q.1 : ℂ) = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hre : 0 < (q.1 : ℂ).re := _root_.RHTower.xiZeroCopy_re_pos q
      rw [hn] at hre; simp at hre; linarith
    have hne1 : (q.1 : ℂ) ≠ 1 := fun h1 => by
      have hlt : (q.1 : ℂ).re < 1 := _root_.RHTower.xiZeroCopy_re_lt_one q
      rw [h1] at hlt; norm_num at hlt
    exact (hRH (q.1 : ℂ) hζ htriv hne1).le
  have hsub : Icc a b ⊆ Ioi (_root_.RHTower.zeroReSup / 2) := fun σ hσ => by
    change _root_.RHTower.zeroReSup / 2 < σ
    linarith only [hΘ_le, ha, hσ.1]
  have hx0_mem : (2 : ℝ) ∈ Ioi (_root_.RHTower.zeroReSup / 2) := by
    change _root_.RHTower.zeroReSup / 2 < 2
    linarith only [hΘ_le]
  have hfx0_ne : (abelErrorIntegral (((2 * (2 : ℝ) : ℝ) : ℂ))).re ≠ 0 := by
    have hpos := abelErrorIntegral_four_re_pos
    have h4 : (((2 * (2 : ℝ) : ℝ) : ℂ)) = (4 : ℂ) := by push_cast; norm_num
    rw [h4]; linarith only [hpos]
  have hfin := finite_zeros_of_analyticOnNhd isPreconnected_Ioi
    analyticOnNhd_abelErrorIntegral_realSlice hx0_mem hfx0_ne isCompact_Icc hsub
  refine ⟨hfin, fun σ hσ hne t ht k₀ hk₀ α hα_lo hα_hi c hc => ?_⟩
  exact unshifted_smoothBornCoefficient_diverges_of_abelErrorIntegral_ne_zero
    (le_trans ha hσ.1) (lt_of_le_of_lt hσ.2 hb)
    (by linarith only [hΘ_le, ha, hσ.1]) hne ht hk₀ hα_lo hα_hi hc

/-! ### Section 5: Universal All-Strip `(0, 1 / 2)` Critical-Exponent Equivalence for `renormSmoothBornCoefficient` -/

/-- **Any power upper bound on `bornCoefficient - renormSmoothBornCoefficient c₁ c₀` at ONE single
`(σ, t, k₀)` (`0 < σ < 1 / 2`, `t ≠ 0`, `k₀ ≠ 0`) forces `zeroReSup ≤ 1 - α` globally:**
neither `σ`, `t`, `k₀`, nor the constants `(c₁, c₀) ∈ ℂ × ℝ` weaken the global zero-free half-plane
`Re z > 1 - α`. -/
theorem zeroReSup_le_one_sub_of_renormSmoothBornCoefficient_power_bound
    (c₁ : ℂ) (c₀ : ℝ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    {C : ℝ} (hC : 0 < C) {N₀ : ℕ}
    (hbnd : ∀ n : ℕ, N₀ ≤ n →
      ((n + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k₀ n - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖ ≤ C) :
    _root_.RHTower.zeroReSup ≤ 1 - α := by
  by_contra hgt
  replace hgt : 1 - α < _root_.RHTower.zeroReSup := not_le.mp hgt
  set β : ℝ := max (α / 2) (1 - (1 - α + _root_.RHTower.zeroReSup) / 2) with hβ_def
  have hβ0 : 0 < β := lt_of_lt_of_le (half_pos hα0) (le_max_left _ _)
  have hβα : β < α := max_lt (by linarith only [hα0]) (by linarith only [hgt])
  have hβ_half : β < 1 / 2 := lt_trans hβα hα_half
  have h1β_lt_sup : 1 - β < _root_.RHTower.zeroReSup := by
    have hm : 1 - (1 - α + _root_.RHTower.zeroReSup) / 2 ≤ β := le_max_right _ _
    linarith only [hm, hgt]
  have herr : ∀ n : ℕ, N₀ ≤ n →
      ‖bornCoefficient σ t k₀ n - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖ ≤
        C * ((n + 2 : ℕ) : ℝ) ^ (-α) := by
    intro n hn
    set xn : ℝ := ((n + 2 : ℕ) : ℝ)
    have hxn_pos : 0 < xn := by dsimp only [xn]; positivity
    have hm := mul_le_mul_of_nonneg_left (hbnd n hn) (Real.rpow_nonneg hxn_pos.le (-α))
    have h1 : xn ^ (-α) *
        (xn ^ α * ‖bornCoefficient σ t k₀ n - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖) =
        ‖bornCoefficient σ t k₀ n - renormSmoothBornCoefficient c₁ c₀ σ t k₀ n‖ := by
      rw [← mul_assoc, ← Real.rpow_add hxn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [h1, mul_comm] at hm
    exact hm
  obtain ⟨M₂, C_HM, hC_HM, hmass_diff⟩ :=
    renorm_smoothMass_sub_bornMass_bound_of_mode_error c₁ c₀ hσ0 hσ1 ht hk₀
      hα0 hβ0 hβα hβ_half hC herr
  obtain ⟨m₀, C_fin, _, hth_upper⟩ :=
    renorm_theta_deficit_bound_of_mass_diff_bound c₀ hσ0 hσ1 hβ0 hβ_half hC_HM hmass_diff
  set b : ℝ := ((1 - β) + _root_.RHTower.zeroReSup) / 2 with hb_def
  have hb_lt_sup : b < _root_.RHTower.zeroReSup := by linarith only [hb_def, h1β_lt_sup]
  have hb_gt_1β : 1 - β < b := by linarith only [hb_def, h1β_lt_sup]
  have hb_pos : 0 < b := by linarith only [hb_gt_1β, hβ_half]
  set η_gap : ℝ := b - (1 - β) with hη_gap
  have hη_pos : 0 < η_gap := by linarith only [hη_gap, hb_gt_1β]
  have hgrow : Tendsto (fun y : ℝ => (y - 1) ^ η_gap) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hlow := _root_.RHTower.frequently_chebyshevPsi_sub_lt_neg_rpow hb_lt_sup
  have hev_y := (eventually_ge_atTop (((m₀ + 6 : ℕ) : ℝ))).and
    (hgrow.eventually_gt_atTop (C_fin + 1))
  obtain ⟨y, hy_lt, hy_ge_m0, hy_gt_C⟩ := (hlow.and_eventually hev_y).exists
  have hy_ge6 : (6 : ℝ) ≤ y := le_trans (by exact_mod_cast (by omega : 6 ≤ m₀ + 6)) hy_ge_m0
  set M : ℕ := ⌊y⌋₊
  have hy_pos : 0 < y := by linarith only [hy_ge6]
  have hM_le_y : (M : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt_M1 : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hM_ge : m₀ + 6 ≤ M := Nat.le_floor hy_ge_m0
  set N : ℕ := M - 2
  have hN_ge_m0 : m₀ ≤ N := by omega
  have hN2_eq : N + 2 = M := by omega
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge4 : (4 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 4 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge4]
  have htheta_fl : Chebyshev.theta y = Chebyshev.theta xN := by
    dsimp only [xN]; rw [hN2_eq, Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast]
  have hth_le_psi : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hdiff_gt : y ^ b - 1 < xN - Chebyshev.theta xN := by
    rw [← htheta_fl]; dsimp only [xN]; rw [hN2_eq]
    linarith only [hy_lt, hth_le_psi, hy_lt_M1]
  have hxb_le_yb : xN ^ b ≤ y ^ b := by
    dsimp only [xN]; rw [hN2_eq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_y hb_pos.le
  have hxN_up : xN - Chebyshev.theta xN ≤ C_fin * xN ^ (1 - β) := hth_upper N hN_ge_m0
  have h1_le_pow : 1 ≤ xN ^ (1 - β) :=
    Real.one_le_rpow (by linarith only [hxN_ge4]) (by linarith only [hβ_half])
  have hxb_lt : xN ^ b < (C_fin + 1) * xN ^ (1 - β) := by
    linarith only [hxb_le_yb, hdiff_gt, hxN_up, h1_le_pow]
  have hxb_split : xN ^ b = xN ^ η_gap * xN ^ (1 - β) := by
    rw [← Real.rpow_add hxN_pos]; congr 1; linarith only [hη_gap]
  rw [hxb_split] at hxb_lt
  have hpow_1β_pos : 0 < xN ^ (1 - β) := Real.rpow_pos_of_pos hxN_pos _
  have hxN_η_lt : xN ^ η_gap < C_fin + 1 := by nlinarith only [hxb_lt, hpow_1β_pos]
  have hy1_le_xN : y - 1 ≤ xN := by dsimp only [xN]; rw [hN2_eq]; linarith only [hy_lt_M1]
  have hy1_pow_le : (y - 1) ^ η_gap ≤ xN ^ η_gap :=
    Real.rpow_le_rpow (by linarith only [hy_ge6]) hy1_le_xN hη_pos.le
  linarith only [hy_gt_C, hy1_pow_le, hxN_η_lt]

/-- **Zero-forced single-mode power excess holds for `renormSmoothBornCoefficient c₁ c₀` at EVERY
`(c₁, c₀) ∈ ℂ × ℝ`:** any left-hand zero `ρ` of `riemannZeta` (`0 < Re ρ < 1 / 2`, `riemannZeta ρ = 0`)
forces `(φ j + 2)^α · ‖bornCoefficient ρ.re ρ.im k₀ (φ j) - renormSmoothBornCoefficient c₁ c₀ ρ.re ρ.im k₀ (φ j)‖ > c`
along an unbounded cutoff sequence for every `(c₁, c₀) ∈ ℂ × ℝ`, `k₀ ≠ 0`, `α ∈ (Re ρ, 1 / 2)`, and `c > 0`. -/
theorem zeta_zero_forces_renormSmoothBornCoefficient_power_excess {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1 / 2) (hζ : riemannZeta ρ = 0)
    (c₁ : ℂ) (c₀ : ℝ) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α : ℝ} (hα_lo : ρ.re < α) (hα_hi : α < 1 / 2) {c : ℝ} (hc : 0 < c) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ j : ℕ,
        c < ((φ j + 2 : ℕ) : ℝ) ^ α *
          ‖bornCoefficient ρ.re ρ.im k₀ (φ j) -
            renormSmoothBornCoefficient c₁ c₀ ρ.re ρ.im k₀ (φ j)‖ := by
  have him_ne : ρ.im ≠ 0 :=
    openStrip_zeta_zero_im_ne_zero ⟨ρ, hρ0, by linarith only [hρ1]⟩ hζ
  have h1_sub_le : 1 - ρ.re ≤ _root_.RHTower.zeroReSup := by
    set w : ℂ := 1 - ρ
    have hw_re : w.re = 1 - ρ.re := by simp [w]
    have hw0 : 0 < w.re := by linarith only [hw_re, hρ1]
    have hw1 : w.re < 1 := by linarith only [hw_re, hρ0]
    have hw_ne1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw1; exact lt_irrefl 1 hw1
    have hζ1 : riemannZeta w = 0 :=
      _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζ hρ0 (by linarith only [hρ1])
    obtain ⟨q, hq⟩ := _root_.RHTower.exists_xiZeroCopy_of_xi_eq_zero
      ((_root_.RHTower.xi_eq_zero_iff hw0 hw_ne1).mpr hζ1)
    have hle := _root_.RHTower.re_le_zeroReSup q
    rwa [hq, hw_re] at hle
  have hfreq : ∃ᶠ n : ℕ in atTop,
      c < ((n + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient ρ.re ρ.im k₀ n - renormSmoothBornCoefficient c₁ c₀ ρ.re ρ.im k₀ n‖ := by
    by_contra hnot_freq
    rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
    obtain ⟨N₀, hN₀⟩ := hnot_freq
    have hsup_le := zeroReSup_le_one_sub_of_renormSmoothBornCoefficient_power_bound
      c₁ c₀ hρ0 hρ1 him_ne hk₀ (lt_trans hρ0 hα_lo) hα_hi hc (N₀ := N₀)
      (fun n hn => not_lt.mp (hN₀ n hn))
    linarith only [h1_sub_le, hsup_le, hα_lo]
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨φ, hφ_mono.tendsto_atTop, hφ⟩

/-- **Across ALL `0 < σ < 1 / 2`, a single `α`-independent constant pair `(c₁, c₀) ∈ ℂ × ℝ` gives
`(N + 2)^α · ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖ → 0` for EVERY
`α < 1 - zeroReSup`:** eliminates both the `σ ≤ 1 / 4` restriction of
`rh_quarter_bornCoefficient_sub_smooth_power_tendsto_zero` and the `σ ≥ 1 / 3` lower-endpoint drift. -/
theorem exists_renormSmoothBornCoefficient_power_tendsto_zero
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (t : ℝ) (k : ℤ) :
    ∃ (c₁ : ℂ) (c₀ : ℝ),
      ∀ {α : ℝ}, α < 1 - _root_.RHTower.zeroReSup →
        Tendsto (fun N : ℕ =>
          ((N + 2 : ℕ) : ℝ) ^ α *
            ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖)
          atTop (𝓝 0) := by
  by_cases h2σ : 2 * σ ≤ _root_.RHTower.zeroReSup
  · refine ⟨0, 0, fun {α} hα => ?_⟩
    simp only [renormSmoothBornCoefficient_zero]
    exact bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min hσ0 hσ1 t k
      (lt_min hα (by linarith only [h2σ, hα]))
  · replace h2σ : _root_.RHTower.zeroReSup < 2 * σ := not_le.mp h2σ
    set s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I
    set s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
    set c₁ : ℂ := -abelErrorIntegral s
    set c₀ : ℝ := -(abelErrorIntegral s₀).re
    refine ⟨c₁, c₀, fun {α} hα => ?_⟩
    set a : ℝ := 1 - 2 * σ with ha_def
    have ha0 : 0 < a := by linarith only [ha_def, hσ1]
    have ha1 : a < 1 := by linarith only [ha_def, hσ0]
    let x : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
    have hx_top : Tendsto x atTop atTop := by
      simpa only [x, Nat.cast_add, Nat.cast_ofNat] using
        tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    let sc : ℕ → ℝ := fun N => a * Real.log (x N) / (x N) ^ a
    let U : ℕ → ℂ := fun N =>
      (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) * (sc N : ℂ)
    let U_sm : ℕ → ℂ := fun N => (smoothPrimeSum s (x N) + c₁) * (sc N : ℂ)
    let V : ℕ → ℂ := fun N => (bornMass σ N : ℂ) * (sc N : ℂ)
    let V_sm : ℕ → ℂ := fun N => (smoothPrimeSum s₀ (x N) + (c₀ : ℂ)) * (sc N : ℂ)
    have hs_re : s.re = 2 * σ := by
      simp only [s, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]; ring
    have hs0_re : s₀.re = 2 * σ := by simp [s₀]
    have hc0_im : (abelErrorIntegral s₀).im = 0 := by
      set θ₀ : ℝ := (_root_.RHTower.zeroReSup + 2 * σ) / 2
      have hint_s0 := (integrableOn_and_tail_bound_abelError (z := s₀) (θ := θ₀)
        (by dsimp only [θ₀]; linarith only [h2σ])
        (by dsimp only [θ₀]; rw [hs0_re]; linarith only [h2σ])).1
      have him_eq : (abelErrorIntegral s₀).im =
          ∫ u in Ioi (2 : ℝ),
            ((_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u).im :=
        (Complex.imCLM.integral_comp_comm hint_s0).symm
      have him_ae : (fun u : ℝ =>
          ((_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u).im) =ᶠ[ae (volume.restrict (Ioi (2 : ℝ)))]
          fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := by have hu2 : 2 < u := hu; linarith only [hu2]
        have hc : (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u =
            ((_root_.RHTower.thetaError u *
              (-2 * σ * (u ^ (-(2 * σ)) / Real.log u) - u ^ (-(2 * σ)) / (Real.log u) ^ 2) : ℝ) : ℂ) := by
          dsimp only [s₀, _root_.RHTower.primeCpowAbelKernel]
          rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hu_pos.le]
          push_cast; ring
        rw [hc, Complex.ofReal_im]
      rw [him_eq, integral_congr_ae him_ae, integral_zero]
    have hc0_eq : (c₀ : ℂ) = -abelErrorIntegral s₀ := by
      dsimp only [c₀]
      apply Complex.ext
      · simp
      · simp [hc0_im]
    have hrem_tail : ∀ {α' : ℝ}, α' < 1 - _root_.RHTower.zeroReSup →
        ∀ z : ℂ, z.re = 2 * σ →
        Tendsto (fun N : ℕ =>
          (x N) ^ α' *
            ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) * (_root_.RHTower.thetaError (x N) : ℂ) +
              (abelErrorIntegral z -
                ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel z u)‖ * sc N) atTop (𝓝 0) := by
      intro α' hα' z hz_re
      set m₁ : ℝ := min (2 * σ) (1 - α') with hm₁_def
      have hm1_gt : _root_.RHTower.zeroReSup < m₁ := lt_min h2σ (by linarith only [hα'])
      set θ : ℝ := (_root_.RHTower.zeroReSup + m₁) / 2 with hθ_def
      have hθ_gt : _root_.RHTower.zeroReSup < θ := by linarith only [hθ_def, hm1_gt]
      have hz_gt_θ : θ < z.re := by
        have hm_le : m₁ ≤ 2 * σ := min_le_left _ _
        linarith only [hθ_def, hm1_gt, hm_le, hz_re]
      have hα'_lt_1θ : α' < 1 - θ := by
        have hm_le : m₁ ≤ 1 - α' := min_le_right _ _
        linarith only [hθ_def, hm1_gt, hm_le]
      set ε' : ℝ := ((1 - θ) - α') / 2 with hε'_def
      have hε'_pos : 0 < ε' := by linarith only [hε'_def, hα'_lt_1θ]
      obtain ⟨K_e', hK_pos, htheta_err'⟩ := exists_thetaError_rpow_bound_of_zeroReSup_lt hθ_gt
      obtain ⟨_, M_z, hMz_pos, htail_z⟩ := integrableOn_and_tail_bound_abelError hθ_gt hz_gt_θ
      set p : ℝ := θ - 2 * σ with hp_def
      set K_tot : ℝ := a * (K_e' + M_z)
      have hmaj_z : Tendsto (fun N : ℕ =>
          K_tot * (Real.log (x N) / (x N) ^ ε') * (x N) ^ (-ε')) atTop (𝓝 0) := by
        have h1 := ((isLittleO_log_rpow_atTop hε'_pos).tendsto_div_nhds_zero.comp hx_top).const_mul K_tot
        have h2 := (tendsto_rpow_neg_atTop hε'_pos).comp hx_top
        have hm := h1.mul h2
        rw [mul_zero] at hm
        exact hm.congr fun N => by dsimp only [Function.comp_apply]
      refine squeeze_zero' (by
        filter_upwards [eventually_ge_atTop 2] with N _
        have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
        have hsc_nn : 0 ≤ sc N :=
          div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
            (Real.rpow_nonneg (by linarith only [hx2]) a)
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hx2]) α') (norm_nonneg _)) hsc_nn)
        ?_ hmaj_z
      filter_upwards [eventually_ge_atTop 2] with N _
      have hx4 : 4 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 4 ≤ N + 2)
      have hx2 : 2 ≤ x N := by linarith only [hx4]
      have hx1 : 1 < x N := by linarith only [hx4]
      have hx_pos : 0 < x N := zero_lt_one.trans hx1
      have hlogx_ge1 : 1 ≤ Real.log (x N) := by
        have hexp4 : Real.exp 1 ≤ x N := by have := Real.exp_one_lt_d9; linarith only [this, hx4]
        have h := Real.log_le_log (Real.exp_pos 1) hexp4
        rwa [Real.log_exp] at h
      have hbnd1 : ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) *
          (_root_.RHTower.thetaError (x N) : ℂ)‖ ≤ K_e' * (x N) ^ p := by
        rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive hx1, Complex.norm_real,
          Real.norm_eq_abs, show 1 - z.re = a by linarith only [hz_re, ha_def]]
        have h1 : (x N) ^ a / Real.log (x N) * |_root_.RHTower.thetaError (x N)| ≤
            (x N) ^ a / Real.log (x N) * (K_e' * (x N) ^ (θ - 1)) :=
          mul_le_mul_of_nonneg_left (htheta_err' (x N) hx2) (by positivity)
        have h2 : (x N) ^ a / Real.log (x N) * (K_e' * (x N) ^ (θ - 1)) =
            K_e' * (x N) ^ p / Real.log (x N) := by
          rw [show (x N) ^ a / Real.log (x N) * (K_e' * (x N) ^ (θ - 1)) =
              K_e' * ((x N) ^ a * (x N) ^ (θ - 1)) / Real.log (x N) by ring,
            ← Real.rpow_add hx_pos, show a + (θ - 1) = p by linarith only [ha_def, hp_def]]
        exact (h1.trans_eq h2).trans (div_le_self (by positivity) hlogx_ge1)
      have hbnd2 : ‖abelErrorIntegral z -
          ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
            _root_.RHTower.primeCpowAbelKernel z u‖ ≤ M_z * (x N) ^ p := by
        have ht := htail_z (x N) hx2
        rwa [hz_re] at ht
      have htot : ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) *
          (_root_.RHTower.thetaError (x N) : ℂ) +
          (abelErrorIntegral z -
            ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel z u)‖ ≤
          (K_e' + M_z) * (x N) ^ p :=
        (norm_add_le _ _).trans ((add_le_add hbnd1 hbnd2).trans_eq (by ring))
      dsimp only [sc]
      have hpow_id : (x N) ^ α' * (x N) ^ p / (x N) ^ a = (1 / (x N) ^ ε') * (x N) ^ (-ε') := by
        rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
          ← Real.rpow_add hx_pos, one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
        congr 1
        linarith only [hp_def, ha_def, hε'_def]
      calc (x N) ^ α' *
            ‖_root_.RHTower.primeCpowAbelPrimitive z (x N) *
                (_root_.RHTower.thetaError (x N) : ℂ) +
              (abelErrorIntegral z -
                ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel z u)‖ *
              (a * Real.log (x N) / (x N) ^ a)
          ≤ (x N) ^ α' * ((K_e' + M_z) * (x N) ^ p) * (a * Real.log (x N) / (x N) ^ a) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hx_pos.le _)) (by positivity)
        _ = K_tot * Real.log (x N) * ((x N) ^ α' * (x N) ^ p / (x N) ^ a) := by
              dsimp only [K_tot]; ring
        _ = K_tot * (Real.log (x N) / (x N) ^ ε') * (x N) ^ (-ε') := by rw [hpow_id]; ring
    have hU_diff : Tendsto (fun N : ℕ => (x N) ^ α * ‖U N - U_sm N‖) atTop (𝓝 0) := by
      refine (hrem_tail hα s hs_re).congr fun N => ?_
      obtain ⟨hid, _⟩ := primeSum_sub_smoothPrimeSum_eq_abel (t := t) k (N := N) hσ0 hσ1
      dsimp only [U, U_sm, sc, c₁]
      have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hsc_pos : 0 ≤ a * Real.log (x N) / (x N) ^ a :=
        div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
          (Real.rpow_nonneg (by linarith only [hx2]) a)
      have hid' : (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) -
          (smoothPrimeSum s (x N) + -abelErrorIntegral s) =
          _root_.RHTower.primeCpowAbelPrimitive s (x N) * (_root_.RHTower.thetaError (x N) : ℂ) +
            (abelErrorIntegral s -
              ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
                _root_.RHTower.primeCpowAbelKernel s u) := by linear_combination hid
      rw [← sub_mul, hid', norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos]; ring
    have hV_diff_any : ∀ {α' : ℝ}, α' < 1 - _root_.RHTower.zeroReSup →
        Tendsto (fun N : ℕ => (x N) ^ α' * ‖V N - V_sm N‖) atTop (𝓝 0) := by
      intro α' hα'
      refine (hrem_tail hα' s₀ hs0_re).congr fun N => ?_
      obtain ⟨_, hid⟩ := primeSum_sub_smoothPrimeSum_eq_abel (t := t) k (N := N) hσ0 hσ1
      dsimp only [V, V_sm, sc]
      rw [hc0_eq]
      have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hsc_pos : 0 ≤ a * Real.log (x N) / (x N) ^ a :=
        div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
          (Real.rpow_nonneg (by linarith only [hx2]) a)
      have hid' : (bornMass σ N : ℂ) - (smoothPrimeSum s₀ (x N) + -abelErrorIntegral s₀) =
          _root_.RHTower.primeCpowAbelPrimitive s₀ (x N) * (_root_.RHTower.thetaError (x N) : ℂ) +
            (abelErrorIntegral s₀ -
              ∫ u in (2 : ℝ)..(x N), (_root_.RHTower.thetaError u : ℂ) *
                _root_.RHTower.primeCpowAbelKernel s₀ u) := by linear_combination hid
      rw [← sub_mul, hid', norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos]; ring
    have hV_diff := hV_diff_any hα
    have hV_lim : Tendsto V atTop (𝓝 1) := by
      have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
      have hc := (Complex.continuous_ofReal.tendsto 1).comp hm
      rw [Complex.ofReal_one] at hc
      refine hc.congr fun N => ?_
      dsimp only [Function.comp_apply, V, sc, x]
      have hcut : cutoff ((N + 2 : ℕ) : ℝ) = N := by unfold cutoff; rw [Nat.floor_natCast]; omega
      rw [powerMass, hcut, bornMass, ← Complex.ofReal_mul, mul_div_assoc]
      have hsum_eq : (∑ p ∈ primes N, (p : ℝ) ^ (a - 1)) = ∑ p ∈ primes N, bornWeight σ p :=
        Finset.sum_congr rfl fun p _ => by
          rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
      rw [hsum_eq]
    have hV_sm_lim : Tendsto V_sm atTop (𝓝 1) := by
      have h1Θ_pos : 0 < 1 - _root_.RHTower.zeroReSup := by
        have h := zeroReSup_le_stage1_vertex; linarith only [h]
      have h0 : Tendsto (fun N => V N - V_sm N) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa only [Real.rpow_zero, one_mul] using hV_diff_any h1Θ_pos
      have hsub := hV_lim.sub h0
      rw [sub_zero] at hsub
      exact hsub.congr fun N => sub_sub_cancel (V N) (V_sm N)
    have hU_bdd : ∀ N : ℕ, ‖U N‖ ≤ ‖V N‖ := by
      intro N
      dsimp only [U, V]; rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [bornMass, Complex.ofReal_sum]
      refine (norm_sum_le _ _).trans ?_
      have hpos_sum : 0 ≤ ∑ p ∈ primes N, bornWeight σ p :=
        Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hpos_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
      have hph_n : ‖(phase t p : ℂ) ^ (-k)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
    have hmaj : Tendsto (fun N : ℕ =>
        ((x N) ^ α * ‖U N - U_sm N‖ * ‖V N‖ +
          ‖V N‖ * ((x N) ^ α * ‖V N - V_sm N‖)) /
          (‖V N‖ * ‖V_sm N‖)) atTop (𝓝 0) := by
      have hnum := (hU_diff.mul hV_lim.norm).add (hV_lim.norm.mul hV_diff)
      have hden := hV_lim.norm.mul hV_sm_lim.norm
      rw [norm_one, mul_one, mul_zero, add_zero] at hnum
      rw [norm_one, mul_one] at hden
      have hq := hnum.div hden one_ne_zero
      rwa [zero_div] at hq
    refine squeeze_zero' (by
      filter_upwards [eventually_ge_atTop 0] with N _
      exact mul_nonneg (Real.rpow_nonneg (by positivity) α) (norm_nonneg _)) ?_ hmaj
    filter_upwards [hV_sm_lim.eventually_ne one_ne_zero] with N hVsm_ne
    have hx1 : 1 < x N := by dsimp only [x]; exact_mod_cast (by omega : 1 < N + 2)
    have hsc_ne : (sc N : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos (mul_pos ha0 (Real.log_pos hx1))
        (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) a)).ne'
    have hbm_pos : 0 < bornMass σ N := by
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have hV_ne : V N ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hbm_pos.ne') hsc_ne
    have hbc_quot : bornCoefficient σ t k N = U N / V N := by
      rw [bornCoefficient_eq_sum]; dsimp only [U, V]; rw [mul_div_mul_right _ _ hsc_ne]
    have hsm_quot : renormSmoothBornCoefficient c₁ c₀ σ t k N = U_sm N / V_sm N := by
      rw [renormSmoothBornCoefficient]; dsimp only [U_sm, V_sm, s, s₀, x]
      rw [mul_div_mul_right _ _ hsc_ne]
    have hdiff_quot : U N / V N - U_sm N / V_sm N =
        ((U N - U_sm N) * V N + U N * (V_sm N - V N)) / (V N * V_sm N) := by
      field_simp [hV_ne, hVsm_ne]; ring
    rw [hbc_quot, hsm_quot, hdiff_quot, norm_div, norm_mul, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hxα_nn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
    calc ((N + 2 : ℕ) : ℝ) ^ α * ‖(U N - U_sm N) * V N + U N * (V_sm N - V N)‖
        ≤ ((N + 2 : ℕ) : ℝ) ^ α *
            (‖(U N - U_sm N) * V N‖ + ‖U N * (V_sm N - V N)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hxα_nn
      _ ≤ ((N + 2 : ℕ) : ℝ) ^ α *
            (‖U N - U_sm N‖ * ‖V N‖ + ‖V N‖ * ‖V N - V_sm N‖) := by
          rw [norm_mul (U N - U_sm N), norm_mul (U N), norm_sub_rev (V_sm N) (V N)]
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hU_bdd N) (norm_nonneg _))) hxα_nn
      _ = _ := by dsimp only [x]; ring

/-- **Universal single-point, single-mode critical-exponent equivalence across all `0 < σ < 1 / 2`:**
at ANY fixed `(σ, t, k₀)` with `0 < σ < 1 / 2`, `t ≠ 0`, `k₀ ≠ 0`, and ANY `α₀ ∈ (0, 1 / 2]`,
existence of power upper bounds for all `α ∈ (0, α₀)` holds **if and only if**
`zeroReSup ≤ 1 - α₀` (equivalently, `riemannZeta z ≠ 0` for all `Re z > 1 - α₀`). -/
theorem renormSmoothBornCoefficient_power_bound_iff_zeroFree_halfPlane
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α₀ : ℝ} (_hα₀0 : 0 < α₀) (hα₀_half : α₀ ≤ 1 / 2) :
    ((∀ α : ℝ, 0 < α → α < α₀ →
        ∃ (c₁ : ℂ) (c₀ C : ℝ), 0 < C ∧
          ∀ N : ℕ,
            ((N + 2 : ℕ) : ℝ) ^ α *
              ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient c₁ c₀ σ t k₀ N‖ ≤ C) ↔
      _root_.RHTower.zeroReSup ≤ 1 - α₀) ∧
    (_root_.RHTower.zeroReSup ≤ 1 - α₀ ↔
      ∀ z : ℂ, 1 - α₀ < z.re → riemannZeta z ≠ 0) := by
  constructor
  · constructor
    · intro hforall
      by_contra hgt
      replace hgt : 1 - α₀ < _root_.RHTower.zeroReSup := not_le.mp hgt
      have hΘ_le1 : _root_.RHTower.zeroReSup ≤ 1 := _root_.RHTower.zeroReSup_le_one
      set α : ℝ := max (α₀ / 2) (1 - (1 - α₀ + _root_.RHTower.zeroReSup) / 2) with hα_def
      have hα0 : 0 < α := lt_of_lt_of_le (half_pos _hα₀0) (le_max_left _ _)
      have hα_lt : α < α₀ := max_lt (by linarith only [_hα₀0]) (by linarith only [hgt])
      obtain ⟨c₁, c₀, C, hC_pos, hC_le⟩ := hforall α hα0 hα_lt
      have hle := zeroReSup_le_one_sub_of_renormSmoothBornCoefficient_power_bound
        c₁ c₀ hσ0 hσ1 ht hk₀ hα0 (lt_of_lt_of_le hα_lt hα₀_half) hC_pos (N₀ := 0)
        (fun n _ => hC_le n)
      have hm : 1 - (1 - α₀ + _root_.RHTower.zeroReSup) / 2 ≤ α := le_max_right _ _
      linarith only [hle, hm, hgt]
    · intro hΘ_le α _ hα_lt
      obtain ⟨c₁, c₀, hlim_all⟩ := exists_renormSmoothBornCoefficient_power_tendsto_zero hσ0 hσ1 t k₀
      have hlim := hlim_all (lt_of_lt_of_le hα_lt (by linarith only [hΘ_le]))
      obtain ⟨C, hC_pos, hC_le⟩ := exists_pos_forall_le_of_tendsto_zero hlim
      exact ⟨c₁, c₀, C, hC_pos, hC_le⟩
  · constructor
    · intro hΘ_le z hz_re hζ
      by_cases hz_ge1 : 1 ≤ z.re
      · exact riemannZeta_ne_zero_of_one_le_re hz_ge1 hζ
      · replace hz_ge1 : z.re < 1 := not_le.mp hz_ge1
        have hz_pos : 0 < z.re := by linarith only [hz_re, hα₀_half]
        have hz_ne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz_ge1; exact lt_irrefl 1 hz_ge1
        obtain ⟨q, hq⟩ := _root_.RHTower.exists_xiZeroCopy_of_xi_eq_zero
          ((_root_.RHTower.xi_eq_zero_iff hz_pos hz_ne1).mpr hζ)
        have hle := _root_.RHTower.re_le_zeroReSup q
        rw [hq] at hle
        linarith only [hz_re, hle, hΘ_le]
    · intro hzf
      refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun q => ?_
      by_contra hgt
      exact hzf (q.1 : ℂ) (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q)

/-- **Proving a matching single-mode power upper bound for one exponent `α ∈ (Re ρ, 1 / 2)` across
the remaining high-ordinate window `20011 / 160000 ≤ Re ρ < 1 / 2`, `184 < |Im ρ|`, is unconditionally
equivalent to `RiemannHypothesis`:** on `(0, 20011 / 160000)` and `|Im ρ| ≤ 184` the exclusion is
already proved unconditionally (`unconditional_left_zero_exclusion_via_matching_mode_power_bound`),
while on `[20011 / 160000, 1 / 2)`, `184 < |Im ρ|`, existence of a matching exponent `α ∈ (Re ρ, 1 / 2)`
is equivalent to `RiemannHypothesis`. -/
theorem rh_iff_matching_renormSmoothBornCoefficient_upper_bound_above_184
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔
      ∀ ρ : ℂ, 20011 / 160000 ≤ ρ.re → ρ.re < 1 / 2 → 184 < |ρ.im| →
        ∃ α : ℝ, ρ.re < α ∧ α < 1 / 2 ∧
          ∃ (c₁ : ℂ) (c₀ C : ℝ), 0 < C ∧
            ∀ N : ℕ,
              ((N + 2 : ℕ) : ℝ) ^ α *
                ‖bornCoefficient ρ.re ρ.im k₀ N -
                  renormSmoothBornCoefficient c₁ c₀ ρ.re ρ.im k₀ N‖ ≤ C := by
  constructor
  · intro hRH ρ hρ_lo hρ_hi _
    have hΘ_le : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
      refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun q => ?_
      have hζ := _root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q
      have htriv : ¬∃ n : ℕ, (q.1 : ℂ) = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre : 0 < (q.1 : ℂ).re := _root_.RHTower.xiZeroCopy_re_pos q
        rw [hn] at hre; simp at hre; linarith
      have hne1 : (q.1 : ℂ) ≠ 1 := fun h1 => by
        have hlt : (q.1 : ℂ).re < 1 := _root_.RHTower.xiZeroCopy_re_lt_one q
        rw [h1] at hlt; norm_num at hlt
      exact (hRH (q.1 : ℂ) hζ htriv hne1).le
    set α : ℝ := (ρ.re + 1 / 2) / 2
    have hα_lo : ρ.re < α := by dsimp only [α]; linarith only [hρ_hi]
    have hα_hi : α < 1 / 2 := by dsimp only [α]; linarith only [hρ_hi]
    obtain ⟨c₁, c₀, hlim_all⟩ := exists_renormSmoothBornCoefficient_power_tendsto_zero
      (by linarith only [hρ_lo]) hρ_hi ρ.im k₀
    have hlim := hlim_all (lt_of_lt_of_le hα_hi (by linarith only [hΘ_le]))
    obtain ⟨C, hC_pos, hC_le⟩ := exists_pos_forall_le_of_tendsto_zero hlim
    exact ⟨α, hα_lo, hα_hi, c₁, c₀, C, hC_pos, hC_le⟩
  · intro hmatch
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro w hgt hw_lt1 hζw
    set ρ : ℂ := 1 - w
    have hρ_re : ρ.re = 1 - w.re := by simp [ρ]
    have hρ0 : 0 < ρ.re := by rw [hρ_re]; linarith only [hw_lt1]
    have hρ1 : ρ.re < 1 / 2 := by rw [hρ_re]; linarith only [hgt]
    have hζρ : riemannZeta ρ = 0 :=
      _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζw
        (by linarith only [hgt]) hw_lt1
    by_cases hreg : ρ.re < 20011 / 160000 ∨ |ρ.im| ≤ 184
    · exact unconditional_left_zero_exclusion_via_matching_mode_power_bound hρ0 hρ1 hreg hζρ
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨hρ_ge, him_gt⟩ := hreg
      obtain ⟨α, hα_lo, hα_hi, c₁, c₀, C, hC_pos, hC_le⟩ :=
        hmatch ρ hρ_ge hρ1 him_gt
      obtain ⟨φ, _, hφ_gt⟩ :=
        zeta_zero_forces_renormSmoothBornCoefficient_power_excess
          hρ0 hρ1 hζρ c₁ c₀ hk₀ hα_lo hα_hi hC_pos
      exact (lt_irrefl C) ((hφ_gt 0).trans_le (hC_le (φ 0)))

/-! ### Section 6: Stage-2 Sub-Farkas-Barrier Global Zero-Abscissa Bound (`zeroReSup ≤ 139987 / 160000 < 14925581 / 17059187`) and Extended Matching Single-Mode Power Upper Bounds on `(0, 20013 / 160000)` -/

/-- **Unconditional Stage-2 global zero-abscissa bound:** the supremum `_root_.RHTower.zeroReSup`
of real parts of nontrivial zeros of `riemannZeta` satisfies `zeroReSup ≤ 139987 / 160000`
(`< 14925581 / 17059187 < 139989 / 160000`), strictly breaking the unconstrained `ℝ³` Stage-1
Farkas barrier `14925581 / 17059187`. -/
theorem zeroReSup_le_stage2_vertex :
    _root_.RHTower.zeroReSup ≤ 139987 / 160000 := by
  refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun z => ?_
  by_contra hgt
  exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_stage2_vertex_lt_re
    (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy z)

/-- `_root_.RHTower.zeroReSup` lies strictly below the unconstrained `ℝ³` Stage-1 Farkas barrier
`14925581 / 17059187`. -/
theorem zeroReSup_lt_stage1_farkas_barrier :
    _root_.RHTower.zeroReSup < 14925581 / 17059187 :=
  zeroReSup_le_stage2_vertex.trans_lt (by norm_num)

/-- **Unconditional Stage-2 left-hand zero-free width:** `20013 / 160000 ≤ 1 - zeroReSup`
(`= 0.12508125 > 2133606 / 17059187 > 20011 / 160000 > 2401 / 19200 > 3001 / 24000`). -/
theorem one_sub_zeroReSup_ge_stage2_left :
    (20013 / 160000 : ℝ) ≤ 1 - _root_.RHTower.zeroReSup := by
  have h := zeroReSup_le_stage2_vertex
  linarith only [h]

/-- **Unconditional unshifted power-scaled convergence below `1 / 3` via `bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min`:**
feeding `zeroReSup ≤ 139987 / 160000` into `bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min`
gives `(N + 2)^α · ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖ → 0` across all
`0 < σ < 1 / 3` and `α < min (20013 / 160000) (1 - 2 * σ)`. -/
theorem unshifted_bornCoefficient_power_tendsto_zero_below_one_third
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_third : σ < 1 / 3) (t : ℝ) (k : ℤ)
    {α : ℝ} (hα : α < min (20013 / 160000) (1 - 2 * σ)) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖) atTop (𝓝 0) := by
  have h1Θ := one_sub_zeroReSup_ge_stage2_left
  refine bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min hσ0
    (by linarith only [hσ_third]) t k ?_
  exact lt_min
    ((lt_of_lt_of_le hα (min_le_left _ _)).trans_le h1Θ)
    (lt_of_lt_of_le hα (min_le_right _ _))

/-- **Unconditional power-scaled convergence of `bornCoefficient - smoothBornCoefficient` across
`0 < σ < 20013 / 160000`:** for every `σ ∈ (0, 20013 / 160000)` (`< 1 / 3`), `t ∈ ℝ`, `k ∈ ℤ`, and
`α < 20013 / 160000`, `(N + 2)^α · ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖ → 0`. -/
theorem unconditional_stage2_matching_bornCoefficient_power_tendsto_zero
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_hi : σ < 20013 / 160000) (t : ℝ) (k : ℤ)
    {α : ℝ} (hα : α < 20013 / 160000) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖) atTop (𝓝 0) :=
  unshifted_bornCoefficient_power_tendsto_zero_below_one_third hσ0
    (by linarith only [hσ_hi]) t k (lt_min hα (by linarith only [hσ_hi, hα]))

/-- **Unconditional Stage-2 matching power-scaled upper bound on `(0, 20013 / 160000)`:**
for every `ρ ∈ ℂ` in `0 < Re ρ < 20013 / 160000` (`> 2133606 / 17059187 > 20011 / 160000`) and
every `k₀ ∈ ℤ`, the explicit midpoint exponent `α = (Re ρ + 20013 / 160000) / 2` satisfies
`Re ρ < α < 1 / 2`, converges to `0` when multiplying
`‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖`, and obeys a uniform
positive upper bound `≤ C` across all `N : ℕ`. -/
theorem unconditional_stage2_matching_bornCoefficient_power_upper_bound
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ_hi : ρ.re < 20013 / 160000) (k₀ : ℤ) :
    let α : ℝ := (ρ.re + 20013 / 160000) / 2
    ρ.re < α ∧ α < 1 / 2 ∧
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ,
        ((N + 2 : ℕ) : ℝ) ^ α *
          ‖bornCoefficient ρ.re ρ.im k₀ N - smoothBornCoefficient ρ.re ρ.im k₀ N‖ ≤ C := by
  intro α
  have hα_lo : ρ.re < α := by dsimp only [α]; linarith only [hρ_hi]
  have hα_st : α < 20013 / 160000 := by dsimp only [α]; linarith only [hρ_hi]
  have hα_hi : α < 1 / 2 := by linarith only [hα_st]
  have hlim := unconditional_stage2_matching_bornCoefficient_power_tendsto_zero hρ0 hρ_hi ρ.im k₀ hα_st
  exact ⟨hα_lo, hα_hi, hlim, exists_pos_forall_le_of_tendsto_zero hlim⟩

/-- **Unconditional Stage-2 left-zero exclusion on `(0, 20013 / 160000)` via the matching single-mode
power upper bound:** for every `ρ ∈ ℂ` with `0 < Re ρ < 1 / 2` and either `Re ρ < 20013 / 160000`
(at all heights) or `|Im ρ| ≤ 184`, `riemannZeta ρ ≠ 0`, proved on `0 < Re ρ < 20013 / 160000`
directly by colliding `unconditional_stage2_matching_bornCoefficient_power_upper_bound` at `k₀ = 1`
against `zeta_zero_forces_direct_bornCoefficient_sub_smooth_power_excess`. -/
theorem unconditional_stage2_left_zero_exclusion_via_matching_mode_power_bound
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1 / 2)
    (hreg : ρ.re < 20013 / 160000 ∨ |ρ.im| ≤ 184) :
    riemannZeta ρ ≠ 0 := by
  rcases hreg with hsub | hlow
  · intro hζ
    obtain ⟨hα_lo, hα_hi, _, C, hC_pos, hC_le⟩ :=
      unconditional_stage2_matching_bornCoefficient_power_upper_bound hρ0 hsub 1
    obtain ⟨φ, _, hφ_gt⟩ :=
      zeta_zero_forces_direct_bornCoefficient_sub_smooth_power_excess
        hρ0 hρ1 hζ one_ne_zero hα_lo hα_hi hC_pos
    exact (lt_irrefl C) ((hφ_gt 0).trans_le (hC_le (φ 0)))
  · exact (GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
      hρ0 (by linarith only [hρ1]) hρ1.ne hlow).1

/-- **Unconditional Stage-2 renormalized single-mode power decay for `σ ≥ 1 / 3` via
`exists_renormSmoothBornCoefficient_power_tendsto_zero`:** feeding `zeroReSup ≤ 139987 / 160000`
directly into `exists_renormSmoothBornCoefficient_power_tendsto_zero` shows that for every
`1 / 3 ≤ σ < 1 / 2`, `t ∈ ℝ`, and `k ∈ ℤ`, there exist `N`-independent constants `(c₁, c₀) ∈ ℂ × ℝ`
such that for every `α < 20013 / 160000`,
`(N + 2)^α · ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖ → 0` and obeys
a uniform positive upper bound across all `N : ℕ`. -/
theorem unconditional_stage2_renormSmoothBornCoefficient_power_tendsto_zero_ge_one_third
    {σ : ℝ} (hσ_third : 1 / 3 ≤ σ) (hσ1 : σ < 1 / 2) (t : ℝ) (k : ℤ) :
    ∃ (c₁ : ℂ) (c₀ : ℝ),
      ∀ {α : ℝ}, α < 20013 / 160000 →
        Tendsto (fun N : ℕ =>
          ((N + 2 : ℕ) : ℝ) ^ α *
            ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖)
          atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ N : ℕ,
            ((N + 2 : ℕ) : ℝ) ^ α *
              ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖ ≤ C := by
  have h1Θ := one_sub_zeroReSup_ge_stage2_left
  obtain ⟨c₁, c₀, hlim_all⟩ := exists_renormSmoothBornCoefficient_power_tendsto_zero
    (by linarith only [hσ_third]) hσ1 t k
  refine ⟨c₁, c₀, fun {α} hα => ?_⟩
  have hlim := hlim_all (lt_of_lt_of_le hα h1Θ)
  exact ⟨hlim, exists_pos_forall_le_of_tendsto_zero hlim⟩

/-- **Unconditional Stage-2 all-strip `(0, 1 / 2)` single-mode power decay up to `20013 / 160000`:**
across ALL `0 < σ < 1 / 2` (combining `0 < σ < 1 / 3` and `1 / 3 ≤ σ < 1 / 2`), `t ∈ ℝ`, and `k ∈ ℤ`,
there exist `(c₁, c₀) ∈ ℂ × ℝ` such that for every `α < 20013 / 160000`,
`(N + 2)^α · ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖ → 0` and is
uniformly bounded across all `N : ℕ`. -/
theorem unconditional_stage2_renormSmoothBornCoefficient_power_upper_bound
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (t : ℝ) (k : ℤ) :
    ∃ (c₁ : ℂ) (c₀ : ℝ),
      ∀ {α : ℝ}, α < 20013 / 160000 →
        Tendsto (fun N : ℕ =>
          ((N + 2 : ℕ) : ℝ) ^ α *
            ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖)
          atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ N : ℕ,
            ((N + 2 : ℕ) : ℝ) ^ α *
              ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖ ≤ C := by
  have h1Θ := one_sub_zeroReSup_ge_stage2_left
  obtain ⟨c₁, c₀, hlim_all⟩ := exists_renormSmoothBornCoefficient_power_tendsto_zero hσ0 hσ1 t k
  refine ⟨c₁, c₀, fun {α} hα => ?_⟩
  have hlim := hlim_all (lt_of_lt_of_le hα h1Θ)
  exact ⟨hlim, exists_pos_forall_le_of_tendsto_zero hlim⟩

/-- **Unconditional cofinite divergence of unshifted `smoothBornCoefficient` widened down to
`(139987 / 320000, 1 / 2)` (`< 14925581 / 34118374`):** on every compact `[a, b] ⊂ (139987 / 320000, 1 / 2)`,
outside at most finitely many roots of `(abelErrorIntegral (2σ)).re`, `(N + 2)^α · ‖bornCoefficient σ t k₀ N -
smoothBornCoefficient σ t k₀ N‖` is unbounded for all `t ≠ 0`, `k₀ ≠ 0`, and `α ∈ (σ, 1 / 2)`. -/
theorem unshifted_smoothBornCoefficient_cofinite_divergence_above_stage2_half
    {a b : ℝ} (ha : 139987 / 320000 < a) (_hab : a ≤ b) (hb : b < 1 / 2) :
    (Icc a b ∩ (fun σ : ℝ => (abelErrorIntegral (((2 * σ : ℝ) : ℂ))).re) ⁻¹' {0}).Finite ∧
    ∀ σ ∈ Icc a b, (abelErrorIntegral (((2 * σ : ℝ) : ℂ))).re ≠ 0 →
      (∀ t : ℝ, t ≠ 0 → |t| ≤ 184 → riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
      ∀ {t : ℝ}, t ≠ 0 → ∀ {k₀ : ℤ}, k₀ ≠ 0 →
        ∀ {α : ℝ}, σ < α → α < 1 / 2 → ∀ {c : ℝ}, 0 < c →
          ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
            ∀ j : ℕ,
              c < ((φ j + 2 : ℕ) : ℝ) ^ α *
                ‖bornCoefficient σ t k₀ (φ j) - smoothBornCoefficient σ t k₀ (φ j)‖ := by
  have hΘ : _root_.RHTower.zeroReSup ≤ 139987 / 160000 := zeroReSup_le_stage2_vertex
  have hsub : Icc a b ⊆ Ioi (_root_.RHTower.zeroReSup / 2) := fun σ hσ => by
    change _root_.RHTower.zeroReSup / 2 < σ
    linarith only [hΘ, ha, hσ.1]
  have hx0_mem : (2 : ℝ) ∈ Ioi (_root_.RHTower.zeroReSup / 2) := by
    change _root_.RHTower.zeroReSup / 2 < 2
    linarith only [hΘ]
  have hfx0_ne : (abelErrorIntegral (((2 * (2 : ℝ) : ℝ) : ℂ))).re ≠ 0 := by
    have hpos := abelErrorIntegral_four_re_pos
    have h4 : (((2 * (2 : ℝ) : ℝ) : ℂ)) = (4 : ℂ) := by push_cast; norm_num
    rw [h4]; linarith only [hpos]
  have hfin := finite_zeros_of_analyticOnNhd isPreconnected_Ioi
    analyticOnNhd_abelErrorIntegral_realSlice hx0_mem hfx0_ne isCompact_Icc hsub
  refine ⟨hfin, fun σ hσ hne => ⟨?_, ?_⟩⟩
  · intro t _ ht184
    have hσ0 : 0 < σ := by linarith only [ha, hσ.1]
    have hσ1 : σ < 1 / 2 := lt_of_le_of_lt hσ.2 hb
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    exact (GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
      (by rw [hre]; exact hσ0) (by rw [hre]; linarith only [hσ1]) (by rw [hre]; exact hσ1.ne)
      (by rw [him]; exact ht184)).1
  · intro t ht k₀ hk₀ α hα_lo hα_hi c hc
    exact unshifted_smoothBornCoefficient_diverges_of_abelErrorIntegral_ne_zero
      (by linarith only [ha, hσ.1]) (lt_of_le_of_lt hσ.2 hb)
      (by linarith only [hΘ, ha, hσ.1]) hne ht hk₀ hα_lo hα_hi hc

/-- **Tightened Stage-2 RH equivalence on `[20013 / 160000, 1 / 2)`, `184 < |Im ρ|`:**
proving a matching single-mode power upper bound for one exponent `α ∈ (Re ρ, 1 / 2)` across
`20013 / 160000 ≤ Re ρ < 1 / 2`, `184 < |Im ρ|`, is unconditionally equivalent to `RiemannHypothesis`. -/
theorem rh_iff_stage2_matching_renormSmoothBornCoefficient_upper_bound_above_184
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔
      ∀ ρ : ℂ, 20013 / 160000 ≤ ρ.re → ρ.re < 1 / 2 → 184 < |ρ.im| →
        ∃ α : ℝ, ρ.re < α ∧ α < 1 / 2 ∧
          ∃ (c₁ : ℂ) (c₀ C : ℝ), 0 < C ∧
            ∀ N : ℕ,
              ((N + 2 : ℕ) : ℝ) ^ α *
                ‖bornCoefficient ρ.re ρ.im k₀ N -
                  renormSmoothBornCoefficient c₁ c₀ ρ.re ρ.im k₀ N‖ ≤ C := by
  constructor
  · intro hRH ρ hρ_lo hρ_hi him
    exact (rh_iff_matching_renormSmoothBornCoefficient_upper_bound_above_184 hk₀).mp hRH
      ρ (by linarith only [hρ_lo]) hρ_hi him
  · intro hmatch
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro w hgt hw_lt1 hζw
    set ρ : ℂ := 1 - w
    have hρ_re : ρ.re = 1 - w.re := by simp [ρ]
    have hρ0 : 0 < ρ.re := by rw [hρ_re]; linarith only [hw_lt1]
    have hρ1 : ρ.re < 1 / 2 := by rw [hρ_re]; linarith only [hgt]
    have hζρ : riemannZeta ρ = 0 :=
      _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζw
        (by linarith only [hgt]) hw_lt1
    by_cases hreg : ρ.re < 20013 / 160000 ∨ |ρ.im| ≤ 184
    · exact unconditional_stage2_left_zero_exclusion_via_matching_mode_power_bound hρ0 hρ1 hreg hζρ
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨hρ_ge, him_gt⟩ := hreg
      obtain ⟨α, hα_lo, hα_hi, c₁, c₀, C, hC_pos, hC_le⟩ :=
        hmatch ρ hρ_ge hρ1 him_gt
      obtain ⟨φ, _, hφ_gt⟩ :=
        zeta_zero_forces_renormSmoothBornCoefficient_power_excess
          hρ0 hρ1 hζρ c₁ c₀ hk₀ hα_lo hα_hi hC_pos
      exact (lt_irrefl C) ((hφ_gt 0).trans_le (hC_le (φ 0)))

#print axioms zeroReSup_le_stage2_vertex
#print axioms zeroReSup_lt_stage1_farkas_barrier
#print axioms one_sub_zeroReSup_ge_stage2_left
#print axioms unshifted_bornCoefficient_power_tendsto_zero_below_one_third
#print axioms unconditional_stage2_matching_bornCoefficient_power_tendsto_zero
#print axioms unconditional_stage2_matching_bornCoefficient_power_upper_bound
#print axioms unconditional_stage2_left_zero_exclusion_via_matching_mode_power_bound
#print axioms unconditional_stage2_renormSmoothBornCoefficient_power_tendsto_zero_ge_one_third
#print axioms unconditional_stage2_renormSmoothBornCoefficient_power_upper_bound
#print axioms unshifted_smoothBornCoefficient_cofinite_divergence_above_stage2_half
#print axioms rh_iff_stage2_matching_renormSmoothBornCoefficient_upper_bound_above_184

#print axioms zeroReSup_le_stage1_vertex
#print axioms one_sub_zeroReSup_ge_stage1_left
#print axioms bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min
#print axioms unconditional_matching_bornCoefficient_power_tendsto_zero
#print axioms unconditional_matching_bornCoefficient_power_upper_bound
#print axioms rh_one_third_matching_bornCoefficient_power_upper_bound
#print axioms unconditional_left_zero_exclusion_via_matching_mode_power_bound
#print axioms differentiableOn_abelErrorIntegral
#print axioms abelErrorIntegral_four_re_pos
#print axioms unshifted_smoothBornCoefficient_diverges_of_abelErrorIntegral_ne_zero
#print axioms unshifted_smoothBornCoefficient_cofinite_divergence_above_stage1_half
#print axioms rh_unshifted_smoothBornCoefficient_cofinite_divergence_above_one_third
#print axioms zeroReSup_le_one_sub_of_renormSmoothBornCoefficient_power_bound
#print axioms zeta_zero_forces_renormSmoothBornCoefficient_power_excess
#print axioms exists_renormSmoothBornCoefficient_power_tendsto_zero
#print axioms renormSmoothBornCoefficient_power_bound_iff_zeroFree_halfPlane
#print axioms rh_iff_matching_renormSmoothBornCoefficient_upper_bound_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn
