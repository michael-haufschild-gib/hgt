import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AntipodalAmplificationAndMultiPointWitnessExclusion
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage3LeverArmZeroFreeHalfPlane
import GaloisForLFunctions.RHTower.EMCarrier
import GaloisForLFunctions.RHTower.ZetaVoroninUniversalityOnCompactSets

/-!
# High-Cutoff Extinction of Unrenormalized Reflected Domination and Sub-Quadratic Euler–Maclaurin Antipodal Amplification on Route RSD

This module diagnoses the structural cutoff-extinction and small-value obstructions in Live Route
RSD (`left_strict_witness_of_dirichlet_domination_above_oneHundredEightyFour`) and establishes its
`ζ`-free, `χ`-free pole-subtracted Euler–Maclaurin positive survivor:

1. **Small-value cap, high-cutoff extinction, and Voronin positive-density failure of unrenormalized
   `gN` domination (`rsd_domination_forces_two_le_and_reflected_cap`,
   `tendsto_norm_dirichletPoly_reflected_div_zero`,
   `finite_rsd_winning_cutoffs_on_left_strip`,
   `pos_density_voronin_nonzeros_violating_rsd_through_two`)**:
   for `0 < Re s < 1 / 2` and `w = 1 - conj s`, the unrenormalized reflected Dirichlet domination
   `‖dirichletPoly N (conj s)‖ + ‖riemannZeta w - gN N w‖ < ‖dirichletPoly N w‖`:
   - fails universally at `N = 0` and `N = 1`,
   - forces `‖dirichletPoly N (conj s)‖ < ‖riemannZeta w‖ / (1 - ‖zetaChi w‖)` whenever `‖zetaChi w‖ < 1`,
   - satisfies `‖dirichletPoly N (conj s)‖ → +∞` and `‖dirichletPoly N w‖ / ‖dirichletPoly N (conj s)‖ → 0`
     as `N → ∞` at **every** strip point `0 < Re s < 1 / 2` (zero or non-zero of `ζ` alike), rendering
     both the relaxed winning cutoff set and the `χ`-weighted winning cutoff set strictly finite
     (`Set.Finite`), and
   - fails across `N ∈ {0, 1, 2}` on a positive-lower-density set of heights `τ > 184` on every line
     `1 / 2 < σ < 1` at which `ζ(σ + i τ) ≠ 0` and `ζ(1 - σ - i τ) ≠ 0`.

2. **`ζ`-free fast-exponent reflected `emCarrier` amplification, reversed antipodal domination, and
   four-way `RiemannHypothesis` equivalence (`emTruncationBound`,
   `left_strict_witness_of_reflected_emCarrier_domination`,
   `antipodal_emCarrier_domination_equivalences_above_184`,
   `rh_iff_reflected_and_antipodal_emCarrier_domination_sub_69993_above_184`)**:
   replacing `dirichletPoly N` by `RHTower.emCarrier N z = dirichletPoly N z + N^(1 - z) / (z - 1)`:
   - eliminates `riemannZeta` and `zetaChi` completely from the domination certificate,
   - upgrades truncation error decay at `w = 1 - conj s` from `O(N^{-Re s})` to the fast right-strip
     rate `‖1 - conj s‖ / (1 - Re s) · N^{-(1 - Re s)}` (`1 - Re s > 1 / 2`), amplifying any single
     finite witness `N ≥ 1` by `(|Im s| / 7)^(1/2 - Re s) > 1` into a lower bound on `‖ζ(s)‖` and
     `HasStrictPrimeGasWitness s hs0 Λ`,
   - restores an infinite cofinal ray `∀ᶠ N in atTop` of winning cutoffs at every non-zero `ζ(s) ≠ 0`
     above height `184` (both for single-side reflected `emCarrier` domination and for reversed
     two-side antipodal domination `κ ‖emCarrier N (1 - conj s)‖ + E_EM(N, s) < ‖emCarrier N s‖`
     with `0 ≤ κ < (|Im s| / 7)^(1/2 - Re s)`, in particular `κ = 1`), and
   - yields a four-way unconditional equivalence with `RiemannHypothesis` on the Stage-3 residual
     left strip `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedDomination

open Complex Filter Set Metric MeasureTheory
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped Topology ComplexConjugate BigOperators ENNReal

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Small-Value Cap, High-Cutoff Extinction, and Voronin Failure of Unrenormalized `gN` Domination -/

/-- **Small-value reflected-Dirichlet cap and low-cutoff exclusion (`N ≥ 2`):**
for every `w ∈ ℂ` with `‖zetaChi w‖ < 1` and every `N : ℕ`, if the unrenormalized Route RSD
domination inequality `‖dirichletPoly N (1 - w)‖ + ‖riemannZeta w - gN N w‖ < ‖dirichletPoly N w‖`
holds, then `2 ≤ N` and `‖dirichletPoly N (1 - w)‖ < ‖riemannZeta w‖ / (1 - ‖zetaChi w‖)`. -/
theorem rsd_domination_forces_two_le_and_reflected_cap
    {w : ℂ} (hχ : ‖_root_.RHTower.zetaChi w‖ < 1) {N : ℕ}
    (hdom : ‖_root_.RHTower.dirichletPoly N (1 - w)‖ +
        ‖riemannZeta w - _root_.RHTower.gN N w‖ <
      ‖_root_.RHTower.dirichletPoly N w‖) :
    2 ≤ N ∧
      ‖_root_.RHTower.dirichletPoly N (1 - w)‖ <
        ‖riemannZeta w‖ / (1 - ‖_root_.RHTower.zetaChi w‖) := by
  have h2N : 2 ≤ N := by
    by_contra hlt2
    have hle1 : N ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · have h0 : _root_.RHTower.dirichletPoly 0 w = 0 := by simp [_root_.RHTower.dirichletPoly]
      rw [h0, norm_zero] at hdom
      linarith [norm_nonneg (_root_.RHTower.dirichletPoly 0 (1 - w)),
        norm_nonneg (riemannZeta w - _root_.RHTower.gN 0 w)]
    · have hN1 : N = 1 := by omega
      subst hN1
      have h1w : _root_.RHTower.dirichletPoly 1 w = 1 := by simp [_root_.RHTower.dirichletPoly]
      have h1r : _root_.RHTower.dirichletPoly 1 (1 - w) = 1 := by simp [_root_.RHTower.dirichletPoly]
      rw [h1w, h1r, norm_one] at hdom
      linarith [norm_nonneg (riemannZeta w - _root_.RHTower.gN 1 w)]
  have hgn : _root_.RHTower.dirichletPoly N w =
      riemannZeta w - (riemannZeta w - _root_.RHTower.gN N w) -
        _root_.RHTower.zetaChi w * _root_.RHTower.dirichletPoly N (1 - w) := by
    have hdef : _root_.RHTower.gN N w =
        _root_.RHTower.dirichletPoly N w +
          _root_.RHTower.zetaChi w * _root_.RHTower.dirichletPoly N (1 - w) := rfl
    rw [hdef]
    ring
  have htri : ‖_root_.RHTower.dirichletPoly N w‖ ≤
      ‖riemannZeta w‖ + ‖riemannZeta w - _root_.RHTower.gN N w‖ +
        ‖_root_.RHTower.zetaChi w‖ * ‖_root_.RHTower.dirichletPoly N (1 - w)‖ := by
    rw [hgn]
    have h1 := norm_sub_le
      (riemannZeta w - (riemannZeta w - _root_.RHTower.gN N w))
      (_root_.RHTower.zetaChi w * _root_.RHTower.dirichletPoly N (1 - w))
    have h2 := norm_sub_le (riemannZeta w) (riemannZeta w - _root_.RHTower.gN N w)
    rw [norm_mul] at h1
    linarith
  have hden_pos : 0 < 1 - ‖_root_.RHTower.zetaChi w‖ := sub_pos.mpr hχ
  refine ⟨h2N, (lt_div_iff₀ hden_pos).mpr ?_⟩
  nlinarith

/-- **High-cutoff inverted-pole extinction across `0 < Re s < 1 / 2`:**
at **every** left-strip point `s` (`0 < Re s < 1 / 2`, whether `ζ(s) = 0` or `ζ(s) ≠ 0`),
`‖dirichletPoly N (conj s)‖ → +∞` at rate `Θ(N^{1 - Re s})` while `dirichletPoly N (1 - conj s)`
grows only as `O(N^{Re s})`, so their modulus ratio tends to `0` as `N → ∞`. -/
theorem tendsto_norm_dirichletPoly_reflected_div_zero
    {s : ℂ} (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) :
    Tendsto (fun N : ℕ => ‖_root_.RHTower.dirichletPoly N (conj s)‖) atTop atTop ∧
      Tendsto
        (fun N : ℕ =>
          ‖_root_.RHTower.dirichletPoly N (1 - conj s)‖ /
            ‖_root_.RHTower.dirichletPoly N (conj s)‖)
        atTop (𝓝 0) := by
  set w : ℂ := 1 - conj s
  have hw_re : w.re = 1 - s.re := by simp [w]
  have hcs_re : (conj s).re = s.re := Complex.conj_re s
  have hw0 : 0 < w.re := by rw [hw_re]; linarith
  have hw1 : w.re < 1 := by rw [hw_re]; linarith
  have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
  have hw_ne0 : w ≠ 0 := fun h => hw0.ne' (by rw [h, Complex.zero_re])
  have hcs0 : 0 < (conj s).re := by rw [hcs_re]; exact hs0
  have hcs1 : (conj s).re < 1 := by rw [hcs_re]; linarith
  have hcs_ne1 : conj s ≠ 1 := fun h => hcs1.ne (by rw [h, Complex.one_re])
  have h1w : 1 - w = conj s := by simp [w]
  have h1cs : 1 - conj s = w := rfl
  have hem_env : ∀ {z : ℂ}, 0 < z.re → z ≠ 1 → ∀ {N : ℕ}, 1 ≤ N →
      ‖_root_.RHTower.dirichletPoly N z - (N : ℂ) ^ (1 - z) / (1 - z)‖ ≤
        ‖riemannZeta z‖ + ‖z‖ / z.re := by
    intro z hz0 hzne1 N hN
    have hid : _root_.RHTower.dirichletPoly N z - (N : ℂ) ^ (1 - z) / (1 - z) =
        riemannZeta z - (riemannZeta z - _root_.RHTower.emCarrier N z) := by
      unfold _root_.RHTower.emCarrier _root_.RHTower.emPole
      have hneg : (N : ℂ) ^ (1 - z) / (z - 1) = -((N : ℂ) ^ (1 - z) / (1 - z)) := by
        rw [show (z - 1 : ℂ) = -(1 - z) by ring, div_neg]
      rw [hneg]
      ring
    rw [hid]
    have h1 := norm_sub_le (riemannZeta z) (riemannZeta z - _root_.RHTower.emCarrier N z)
    have h2 := _root_.RHTower.zeta_sub_emCarrier_norm_le hN hz0 hzne1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hrp_le1 : (N : ℝ) ^ (-z.re) ≤ 1 := by
      calc (N : ℝ) ^ (-z.re) ≤ (N : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hrem : ‖z‖ * (N : ℝ) ^ (-z.re) / z.re ≤ ‖z‖ / z.re := by
      have hm := mul_le_mul_of_nonneg_left hrp_le1 (norm_nonneg z)
      rw [mul_one] at hm
      exact div_le_div_of_nonneg_right hm hz0.le
    linarith
  set Bw : ℝ := ‖riemannZeta w‖ + ‖w‖ / w.re
  set Bcs : ℝ := ‖riemannZeta (conj s)‖ + ‖conj s‖ / (conj s).re
  have hnum_lim : Tendsto
      (fun N : ℕ => ‖_root_.RHTower.dirichletPoly N w‖ / (N : ℝ) ^ (1 - s.re))
      atTop (𝓝 0) := by
    have hgap1 : 0 < 1 - 2 * s.re := by linarith
    have hgap2 : 0 < 1 - s.re := by linarith
    have hm1 := (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap1).const_mul
      (1 / ‖conj s‖)
    have hm2 := (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap2).const_mul Bw
    rw [mul_zero] at hm1 hm2
    have hmaj := hm1.add hm2
    rw [add_zero] at hmaj
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 1] with N _
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hbd := hem_env hw0 hw_ne1 hN
      have htri : ‖_root_.RHTower.dirichletPoly N w‖ ≤
          ‖(N : ℂ) ^ (1 - w) / (1 - w)‖ + Bw := by
        have h := norm_sub_norm_le (_root_.RHTower.dirichletPoly N w)
          ((N : ℂ) ^ (1 - w) / (1 - w))
        dsimp only [Bw]; linarith
      rw [h1w, norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, hcs_re] at htri
      calc ‖_root_.RHTower.dirichletPoly N w‖ / (N : ℝ) ^ (1 - s.re)
          ≤ ((N : ℝ) ^ s.re / ‖conj s‖ + Bw) / (N : ℝ) ^ (1 - s.re) :=
            div_le_div_of_nonneg_right htri (Real.rpow_nonneg hN_pos.le _)
        _ = (1 / ‖conj s‖) * ((N : ℝ) ^ s.re / (N : ℝ) ^ (1 - s.re)) +
              Bw * ((N : ℝ) ^ (1 - s.re))⁻¹ := by ring
        _ = (1 / ‖conj s‖) * (N : ℝ) ^ (-(1 - 2 * s.re)) + Bw * (N : ℝ) ^ (-(1 - s.re)) := by
            rw [← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]
            congr 3; ring
  have hden_lim : Tendsto
      (fun N : ℕ => ‖_root_.RHTower.dirichletPoly N (conj s)‖ / (N : ℝ) ^ (1 - s.re))
      atTop (𝓝 (1 / ‖w‖)) := by
    have hgap2 : 0 < 1 - s.re := by linarith
    have herr0 := (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap2).const_mul Bcs
    rw [mul_zero] at herr0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 / ‖w‖ - Bcs * (N : ℝ) ^ (-(1 - s.re)))
      (h := fun N : ℕ => 1 / ‖w‖ + Bcs * (N : ℝ) ^ (-(1 - s.re)))
      (by simpa using tendsto_const_nhds.sub herr0)
      (by simpa using tendsto_const_nhds.add herr0) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hbd := hem_env hcs0 hcs_ne1 hN
      have htri : ‖(N : ℂ) ^ (1 - conj s) / (1 - conj s)‖ - Bcs ≤
          ‖_root_.RHTower.dirichletPoly N (conj s)‖ := by
        have h := norm_sub_norm_le ((N : ℂ) ^ (1 - conj s) / (1 - conj s))
          (_root_.RHTower.dirichletPoly N (conj s))
        rw [norm_sub_rev] at h
        dsimp only [Bcs]; linarith
      rw [h1cs, norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, hw_re] at htri
      have hrp_pos : 0 < (N : ℝ) ^ (1 - s.re) := Real.rpow_pos_of_pos hN_pos _
      have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne0
      calc 1 / ‖w‖ - Bcs * (N : ℝ) ^ (-(1 - s.re))
          = ((N : ℝ) ^ (1 - s.re) / ‖w‖ - Bcs) / (N : ℝ) ^ (1 - s.re) := by
            rw [Real.rpow_neg hN_pos.le]
            field_simp [hrp_pos.ne', hw_norm_ne]
        _ ≤ ‖_root_.RHTower.dirichletPoly N (conj s)‖ / (N : ℝ) ^ (1 - s.re) :=
            div_le_div_of_nonneg_right htri hrp_pos.le
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hbd := hem_env hcs0 hcs_ne1 hN
      have htri : ‖_root_.RHTower.dirichletPoly N (conj s)‖ ≤
          ‖(N : ℂ) ^ (1 - conj s) / (1 - conj s)‖ + Bcs := by
        have h := norm_sub_norm_le (_root_.RHTower.dirichletPoly N (conj s))
          ((N : ℂ) ^ (1 - conj s) / (1 - conj s))
        dsimp only [Bcs]; linarith
      rw [h1cs, norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, hw_re] at htri
      have hrp_pos : 0 < (N : ℝ) ^ (1 - s.re) := Real.rpow_pos_of_pos hN_pos _
      have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne0
      calc ‖_root_.RHTower.dirichletPoly N (conj s)‖ / (N : ℝ) ^ (1 - s.re)
          ≤ ((N : ℝ) ^ (1 - s.re) / ‖w‖ + Bcs) / (N : ℝ) ^ (1 - s.re) :=
            div_le_div_of_nonneg_right htri hrp_pos.le
        _ = 1 / ‖w‖ + Bcs * (N : ℝ) ^ (-(1 - s.re)) := by
            rw [Real.rpow_neg hN_pos.le]
            field_simp [hrp_pos.ne', hw_norm_ne]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
  have hw_inv_pos : 0 < (1 : ℝ) / ‖w‖ := div_pos zero_lt_one hw_pos
  have hden_top : Tendsto (fun N : ℕ => ‖_root_.RHTower.dirichletPoly N (conj s)‖) atTop atTop := by
    have hrpow_top : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s.re)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - s.re)).comp tendsto_natCast_atTop_atTop
    have hmul_top := hrpow_top.atTop_mul_const (half_pos hw_inv_pos)
    refine tendsto_atTop_mono' atTop ?_ hmul_top
    filter_upwards [eventually_ge_atTop 1,
      hden_lim.eventually (Ioi_mem_nhds (half_lt_self hw_inv_pos))] with N hN hgt
    have hrp_pos : 0 < (N : ℝ) ^ (1 - s.re) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hN : (0 : ℝ) < N) _
    have hmul := (lt_div_iff₀ hrp_pos).mp hgt
    linarith
  have hquot := hnum_lim.div hden_lim hw_inv_pos.ne'
  rw [zero_div] at hquot
  refine ⟨hden_top, hquot.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hrp_ne : ((N : ℝ) ^ (1 - s.re)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN : (0 : ℝ) < N) _).ne'
  exact div_div_div_cancel_right₀ hrp_ne _ _

/-- **Strict finiteness of winning Route RSD cutoffs across `0 < Re s < 1 / 2`:**
at every left-strip point `s` (`0 < Re s < 1 / 2`), **both** the relaxed winning cutoff set
`{N : ℕ | ‖dirichletPoly N (conj s)‖ + ‖ζ(1 - conj s) - gN N (1 - conj s)‖ < ‖dirichletPoly N (1 - conj s)‖}`
and the `χ`-weighted winning cutoff set
`{N : ℕ | ‖zetaChi (1 - conj s) * dirichletPoly N (conj s)‖ + ‖ζ(1 - conj s) - gN N (1 - conj s)‖ < ‖dirichletPoly N (1 - conj s)‖}`
are strictly finite (`Set.Finite`). -/
theorem finite_rsd_winning_cutoffs_on_left_strip
    {s : ℂ} (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) :
    {N : ℕ | ‖_root_.RHTower.dirichletPoly N (conj s)‖ +
        ‖riemannZeta (1 - conj s) - _root_.RHTower.gN N (1 - conj s)‖ <
      ‖_root_.RHTower.dirichletPoly N (1 - conj s)‖}.Finite ∧
    {N : ℕ | ‖_root_.RHTower.zetaChi (1 - conj s) * _root_.RHTower.dirichletPoly N (conj s)‖ +
        ‖riemannZeta (1 - conj s) - _root_.RHTower.gN N (1 - conj s)‖ <
      ‖_root_.RHTower.dirichletPoly N (1 - conj s)‖}.Finite := by
  obtain ⟨hden_top, hlim⟩ := tendsto_norm_dirichletPoly_reflected_div_zero hs0 hhi
  have hw0 : 0 < (1 - conj s).re := by simp; linarith
  have hw1 : (1 - conj s).re < 1 := by simp; linarith
  have hchi_prod := _root_.RHTower.zetaChi_mul_one_sub_of_mem_strip hw0 hw1
  have hchi_ne : _root_.RHTower.zetaChi (1 - conj s) ≠ 0 := left_ne_zero_of_mul_eq_one hchi_prod
  have hchi_pos : 0 < ‖_root_.RHTower.zetaChi (1 - conj s)‖ := norm_pos_iff.mpr hchi_ne
  set ε : ℝ := min (1 / 2 : ℝ) (‖_root_.RHTower.zetaChi (1 - conj s)‖ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hchi_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hden_top.eventually_gt_atTop 0).and (hlim.eventually (Iio_mem_nhds hε_pos)))
  have hfin_bdd : (Set.Iio N₀).Finite := Set.finite_lt_nat N₀
  refine ⟨hfin_bdd.subset fun N hN => ?_, hfin_bdd.subset fun N hN => ?_⟩
  · rw [Set.mem_setOf_eq] at hN
    rw [Set.mem_Iio]
    by_contra hge
    obtain ⟨hden_pos, hrat⟩ := hN₀ N (not_lt.mp hge)
    have hmul := (div_lt_iff₀ hden_pos).mp hrat
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    nlinarith [norm_nonneg (riemannZeta (1 - conj s) - _root_.RHTower.gN N (1 - conj s))]
  · rw [Set.mem_setOf_eq] at hN
    rw [Set.mem_Iio]
    by_contra hge
    obtain ⟨hden_pos, hrat⟩ := hN₀ N (not_lt.mp hge)
    have hmul := (div_lt_iff₀ hden_pos).mp hrat
    have hε2 : ε ≤ ‖_root_.RHTower.zetaChi (1 - conj s)‖ / 2 := min_le_right _ _
    rw [norm_mul] at hN
    nlinarith [norm_nonneg (riemannZeta (1 - conj s) - _root_.RHTower.gN N (1 - conj s))]

/-- **Positive-lower-density Voronin non-zero failure across `N ∈ {0, 1, 2}` above height `184`:**
on every vertical line `1 / 2 < σ < 1`, there exists `c > 0` such that on at least `c T` of heights
`τ ∈ [0, T]` (`T` large), `184 < τ`, **both** `ζ(σ + i τ) ≠ 0` and `ζ(1 - σ - i τ) ≠ 0`, yet the
unrenormalized Route RSD domination inequality fails for all `N ≤ 2`. -/
theorem pos_density_voronin_nonzeros_violating_rsd_through_two
    {σ : ℝ} (hlo : 1 / 2 < σ) (hhi : σ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal (c * T) ≤
        volume ({τ : ℝ | 184 < τ ∧
          riemannZeta ((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 ∧
          riemannZeta (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I)) ≠ 0 ∧
          ∀ N ≤ 2,
            ¬ (‖_root_.RHTower.dirichletPoly N (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))‖ +
                ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * Complex.I) -
                  _root_.RHTower.gN N ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ <
              ‖_root_.RHTower.dirichletPoly N ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)} ∩ Icc 0 T) := by
  set c_chi : ℝ := 1 - (184 / 7 : ℝ) ^ (-(σ - 1 / 2))
  have hc_chi_pos : 0 < c_chi :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  set c_d2 : ℝ := 1 - (2 : ℝ) ^ (σ - 1)
  have hc_d2_pos : 0 < c_d2 :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  set η : ℝ := (1 / 3 : ℝ) * c_d2 * c_chi
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  obtain ⟨c₀, hc₀_pos, hT₀⟩ :=
    _root_.RHTower.exists_pos_density_zetaTargetReturnSet_const_of_isCompact
      (K := {((σ : ℂ))}) isCompact_singleton
      (fun z hz => by rw [mem_singleton_iff.mp hz, Complex.ofReal_re]; exact ⟨hlo, hhi⟩)
      hη_ne (half_pos hη_pos)
  set S_vor : Set ℝ :=
    _root_.RHTower.zetaTargetReturnSet (fun _ => (η : ℂ)) {((σ : ℂ))} (η / 2)
  set S_bad : Set ℝ :=
    {τ : ℝ | 184 < τ ∧
      riemannZeta ((σ : ℂ) + (τ : ℂ) * Complex.I) ≠ 0 ∧
      riemannZeta (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I)) ≠ 0 ∧
      ∀ N ≤ 2,
        ¬ (‖_root_.RHTower.dirichletPoly N (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))‖ +
            ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * Complex.I) -
              _root_.RHTower.gN N ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ <
          ‖_root_.RHTower.dirichletPoly N ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)}
  have hsub_bad : ∀ {T : ℝ}, S_vor ∩ Icc 185 T ⊆ S_bad ∩ Icc 0 T := by
    intro T τ ⟨hτ_vor, h185, hτT⟩
    refine ⟨?_, ⟨by linarith, hτT⟩⟩
    rw [mem_setOf_eq]
    set w : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
    have happrox : ‖riemannZeta w - (η : ℂ)‖ < η / 2 := hτ_vor (σ : ℂ) (mem_singleton _)
    have hη_norm : ‖(η : ℂ)‖ = η := by
      rw [Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
    have hzw_gt : η / 2 < ‖riemannZeta w‖ := by
      have h := norm_sub_norm_le (η : ℂ) (riemannZeta w)
      rw [norm_sub_rev, hη_norm] at h
      linarith
    have hzw_lt : ‖riemannZeta w‖ < (3 / 2 : ℝ) * η := by
      have h : ‖riemannZeta w‖ ≤ ‖riemannZeta w - (η : ℂ)‖ + ‖(η : ℂ)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (riemannZeta w - (η : ℂ)) (η : ℂ)
      rw [hη_norm] at h
      linarith
    have hzw_ne : riemannZeta w ≠ 0 := norm_pos_iff.mp (lt_trans (half_pos hη_pos) hzw_gt)
    have h1mw_ne : riemannZeta (1 - w) ≠ 0 := by
      intro h0
      have h1mw_re0 : 0 < (1 - w).re := by simp [w]; linarith
      have h1mw_re1 : (1 - w).re < 1 := by simp [w]; linarith
      have hw0 := _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip h0 h1mw_re0 h1mw_re1
      rw [show 1 - (1 - w) = w by ring] at hw0
      exact hzw_ne hw0
    set sL : ℂ := ((1 - σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
    have hsL_re : sL.re = 1 - σ := by simp [sL]
    have hsL_im : |sL.im| = τ := by
      have him : sL.im = τ := by simp [sL]
      rw [him, abs_of_pos (by linarith)]
    have h1csL : 1 - conj sL = w := by
      apply Complex.ext <;> simp [sL, w]
    obtain ⟨-, hchi_le1, hchi_lt2, hchi_lt1⟩ :=
      norm_zetaChi_reflected_le_rpow_above_oneHundredEightyFour
        (s := sL) (by rw [hsL_re]; linarith) (by rw [hsL_re]; linarith) (by rw [hsL_im]; linarith)
    rw [h1csL] at hchi_le1
    rw [hsL_re, show 1 / 2 - (1 - σ) = σ - 1 / 2 by ring] at hchi_le1 hchi_lt2 hchi_lt1
    have hchi_le_const : ‖_root_.RHTower.zetaChi w‖ < (184 / 7 : ℝ) ^ (-(σ - 1 / 2)) :=
      lt_of_le_of_lt hchi_le1 hchi_lt2
    have hchi_lt_one : ‖_root_.RHTower.zetaChi w‖ < 1 := lt_trans hchi_le_const hchi_lt1
    have hd2_ge : c_d2 ≤ ‖_root_.RHTower.dirichletPoly 2 (1 - w)‖ := by
      have hd2_eq : _root_.RHTower.dirichletPoly 2 (1 - w) = 1 + (2 : ℂ) ^ (w - 1) := by
        unfold _root_.RHTower.dirichletPoly
        rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
          Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
        simp [show -(1 - w) = w - 1 by ring]
      have h2_norm : ‖(2 : ℂ) ^ (w - 1)‖ = (2 : ℝ) ^ (σ - 1) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
        congr 1
        simp [w]
      rw [hd2_eq]
      have h := norm_sub_norm_le (1 : ℂ) (-(2 : ℂ) ^ (w - 1))
      rw [sub_neg_eq_add, norm_one, norm_neg, h2_norm] at h
      exact h
    refine ⟨by linarith, hzw_ne, h1mw_ne, fun N hN2 hdom => ?_⟩
    obtain ⟨h2N, hcap⟩ := rsd_domination_forces_two_le_and_reflected_cap hchi_lt_one hdom
    have hN_eq2 : N = 2 := by omega
    subst hN_eq2
    have h1_sub_pos : 0 < 1 - ‖_root_.RHTower.zetaChi w‖ := sub_pos.mpr hchi_lt_one
    have hmul_lt : ‖_root_.RHTower.dirichletPoly 2 (1 - w)‖ * (1 - ‖_root_.RHTower.zetaChi w‖) <
        ‖riemannZeta w‖ := (lt_div_iff₀ h1_sub_pos).mp hcap
    have hprod_ge : c_d2 * c_chi ≤
        ‖_root_.RHTower.dirichletPoly 2 (1 - w)‖ * (1 - ‖_root_.RHTower.zetaChi w‖) :=
      mul_le_mul hd2_ge (by dsimp only [c_chi]; linarith) hc_chi_pos.le (norm_nonneg _)
    have hprod_pos : 0 < c_d2 * c_chi := mul_pos hc_d2_pos hc_chi_pos
    have hη_32 : (3 / 2 : ℝ) * η = (1 / 2 : ℝ) * (c_d2 * c_chi) := by dsimp only [η]; ring
    linarith
  refine ⟨c₀ / 2, half_pos hc₀_pos, ?_⟩
  filter_upwards [hT₀, eventually_ge_atTop (max 185 (370 / c₀))] with T hT_vol hT_ge
  have hT185 : (185 : ℝ) ≤ T := (le_max_left _ _).trans hT_ge
  have hT_c : 370 / c₀ ≤ T := (le_max_right _ _).trans hT_ge
  have h185_le : 185 ≤ (c₀ / 2) * T := by
    have hm := (div_le_iff₀ hc₀_pos).mp hT_c
    linarith
  have hsplit : S_vor ∩ Icc 0 T ⊆ Icc 0 185 ∪ (S_vor ∩ Icc 185 T) := by
    intro τ ⟨hτS, hτ0, hτT⟩
    by_cases hle : τ ≤ 185
    · exact Or.inl ⟨hτ0, hle⟩
    · exact Or.inr ⟨hτS, le_of_not_ge hle, hτT⟩
  have hvol_union : volume (S_vor ∩ Icc 0 T) ≤
      ENNReal.ofReal 185 + volume (S_bad ∩ Icc 0 T) := by
    calc volume (S_vor ∩ Icc 0 T)
        ≤ volume (Icc (0 : ℝ) 185 ∪ (S_vor ∩ Icc 185 T)) := measure_mono hsplit
      _ ≤ volume (Icc (0 : ℝ) 185) + volume (S_vor ∩ Icc 185 T) := measure_union_le _ _
      _ ≤ ENNReal.ofReal 185 + volume (S_bad ∩ Icc 0 T) := by
          rw [Real.volume_Icc, sub_zero]
          exact add_le_add le_rfl (measure_mono hsub_bad)
  have hsum_le : ENNReal.ofReal 185 + ENNReal.ofReal ((c₀ / 2) * T) ≤
      ENNReal.ofReal 185 + volume (S_bad ∩ Icc 0 T) := by
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 185) (by positivity : 0 ≤ (c₀ / 2) * T)]
    refine (ENNReal.ofReal_le_ofReal (by linarith : 185 + (c₀ / 2) * T ≤ c₀ * T)).trans
      (hT_vol.trans hvol_union)
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum_le

/-! ### Part 2: `ζ`-Free Fast-Exponent Reflected `emCarrier` Amplification and Reversed Antipodal Domination -/

/-- Explicit `ζ`-free first-order Euler–Maclaurin remainder bound `‖z‖ · N^{-Re z} / Re z`
for `RHTower.emCarrier N z` across `0 < Re z`, `z ≠ 1`. -/
def emTruncationBound (N : ℕ) (z : ℂ) : ℝ :=
  ‖z‖ * (N : ℝ) ^ (-z.re) / z.re

theorem tendsto_emTruncationBound_zero {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ => emTruncationBound N z) atTop (𝓝 0) := by
  unfold emTruncationBound
  have hm := ((GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hz).const_mul ‖z‖).div_const z.re
  rwa [mul_zero, zero_div] at hm

theorem tendsto_emCarrier_zeta {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => _root_.RHTower.emCarrier N z) atTop (𝓝 (riemannZeta z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_emTruncationBound_zero hz0)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [norm_sub_rev]
  exact _root_.RHTower.zeta_sub_emCarrier_norm_le hN hz0 hz1

/-- **Sub-quadratic reflected `emCarrier` amplification (`1 - Re s > 1 / 2`):**
at any left-strip point `s` (`0 < Re s < 1 / 2`, `184 < |Im s|`), if a single cutoff `N ≥ 1`
satisfies `emTruncationBound N (1 - conj s) < ‖emCarrier N (1 - conj s)‖` (where the error decays
at the fast right-strip rate `N^{-(1 - Re s)}` with `1 - Re s > 1 / 2`), Spira's Gamma amplification
multiplies the margin by `(|Im s| / 7)^{1/2 - Re s} > 1` to bound `‖ζ(s)‖` below and produce
`HasStrictPrimeGasWitness s hs0 Λ` for every `Λ > 0`. -/
theorem left_strict_witness_of_reflected_emCarrier_domination
    {s : ℂ} (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) (him : 184 < |s.im|)
    {N : ℕ} (hN : 1 ≤ N)
    (hdom : emTruncationBound N (1 - conj s) < ‖_root_.RHTower.emCarrier N (1 - conj s)‖) :
    0 < (|s.im| / 7) ^ (1 / 2 - s.re) *
        (‖_root_.RHTower.emCarrier N (1 - conj s)‖ - emTruncationBound N (1 - conj s)) ∧
    (|s.im| / 7) ^ (1 / 2 - s.re) *
        (‖_root_.RHTower.emCarrier N (1 - conj s)‖ - emTruncationBound N (1 - conj s)) ≤
      ‖riemannZeta s‖ ∧
    riemannZeta s ≠ 0 ∧
    ∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ := by
  set w : ℂ := 1 - conj s
  have hw0 : 0 < w.re := by simp [w]; linarith
  have hw1 : w.re < 1 := by simp [w]; linarith
  have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
  have hem := _root_.RHTower.zeta_sub_emCarrier_norm_le hN hw0 hw_ne1
  have hzw_ge : ‖_root_.RHTower.emCarrier N w‖ - emTruncationBound N w ≤ ‖riemannZeta w‖ := by
    have h := norm_sub_norm_le (_root_.RHTower.emCarrier N w) (riemannZeta w)
    rw [norm_sub_rev] at h
    unfold emTruncationBound
    linarith
  have hspira := (strict_spira_zeta_amplification_above_oneHundredEightyFour hs0 hhi him).1
  have hr_pos : 0 < (|s.im| / 7) ^ (1 / 2 - s.re) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpos : 0 < (|s.im| / 7) ^ (1 / 2 - s.re) *
      (‖_root_.RHTower.emCarrier N w‖ - emTruncationBound N w) :=
    mul_pos hr_pos (sub_pos.mpr hdom)
  have hle : (|s.im| / 7) ^ (1 / 2 - s.re) *
      (‖_root_.RHTower.emCarrier N w‖ - emTruncationBound N w) ≤ ‖riemannZeta s‖ :=
    (mul_le_mul_of_nonneg_left hzw_ge hr_pos.le).trans hspira
  have hζs : riemannZeta s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpos hle)
  exact ⟨hpos, hle, hζs,
    fun {_Λ} hΛ => (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 (by linarith) hΛ).mpr hζs⟩

/-- **Pointwise four-way equivalence of reflected and reversed-antipodal `emCarrier` domination
above height `184` (restoring `∀ᶠ N in atTop` winning rays):**
for every `s` with `0 < Re s < 1 / 2`, `184 < |Im s|`, and every gain `0 ≤ κ < (|Im s| / 7)^{1/2 - Re s}`
(in particular `κ = 1`), `riemannZeta s ≠ 0` is unconditionally equivalent to each of:
1. single-cutoff fast-exponent reflected `emCarrier` domination (`∃ N ≥ 1`),
2. cofinal fast-exponent reflected `emCarrier` domination (`∀ᶠ N in atTop`),
3. single-cutoff reversed two-side antipodal `emCarrier` domination (`∃ N ≥ 1`), and
4. cofinal reversed two-side antipodal `emCarrier` domination (`∀ᶠ N in atTop`). -/
theorem antipodal_emCarrier_domination_equivalences_above_184
    {s : ℂ} (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) (him : 184 < |s.im|)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ_lt : κ < (|s.im| / 7) ^ (1 / 2 - s.re)) :
    (riemannZeta s ≠ 0 ↔
      ∃ N : ℕ, 1 ≤ N ∧
        emTruncationBound N (1 - conj s) < ‖_root_.RHTower.emCarrier N (1 - conj s)‖) ∧
    (riemannZeta s ≠ 0 ↔
      ∀ᶠ N : ℕ in atTop,
        emTruncationBound N (1 - conj s) < ‖_root_.RHTower.emCarrier N (1 - conj s)‖) ∧
    (riemannZeta s ≠ 0 ↔
      ∃ N : ℕ, 1 ≤ N ∧
        κ * ‖_root_.RHTower.emCarrier N (1 - conj s)‖ + emTruncationBound N s <
          ‖_root_.RHTower.emCarrier N s‖) ∧
    (riemannZeta s ≠ 0 ↔
      ∀ᶠ N : ℕ in atTop,
        κ * ‖_root_.RHTower.emCarrier N (1 - conj s)‖ + emTruncationBound N s <
          ‖_root_.RHTower.emCarrier N s‖) := by
  set w : ℂ := 1 - conj s
  have hw0 : 0 < w.re := by simp [w]; linarith
  have hw1 : w.re < 1 := by simp [w]; linarith
  have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
  have hs1 : s.re < 1 := by linarith
  have hs_ne1 : s ≠ 1 := fun h => hs1.ne (by rw [h, Complex.one_re])
  have hzw_pos_of_ne : riemannZeta s ≠ 0 → 0 < ‖riemannZeta w‖ := by
    intro hζs
    by_contra hle0
    have h0 : riemannZeta w = 0 :=
      norm_eq_zero.mp (le_antisymm (not_lt.mp hle0) (norm_nonneg _))
    have hcs0 := _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip h0 hw0 hw1
    rw [show 1 - w = conj s by simp [w], riemannZeta_conj] at hcs0
    have hnorm0 : ‖riemannZeta s‖ = 0 := by
      rw [← Complex.norm_conj (riemannZeta s), hcs0, norm_zero]
    exact hζs (norm_eq_zero.mp hnorm0)
  have hrefl_cof : riemannZeta s ≠ 0 →
      ∀ᶠ N : ℕ in atTop, emTruncationBound N w < ‖_root_.RHTower.emCarrier N w‖ := by
    intro hζs
    have hzw_pos : 0 < ‖riemannZeta w‖ := hzw_pos_of_ne hζs
    have hlim_sub := (tendsto_emCarrier_zeta hw0 hw_ne1).norm.sub (tendsto_emTruncationBound_zero hw0)
    rw [sub_zero] at hlim_sub
    filter_upwards [hlim_sub.eventually (Ioi_mem_nhds hzw_pos)] with N hN
    exact sub_pos.mp hN
  have hantip_cof : riemannZeta s ≠ 0 →
      ∀ᶠ N : ℕ in atTop,
        κ * ‖_root_.RHTower.emCarrier N w‖ + emTruncationBound N s <
          ‖_root_.RHTower.emCarrier N s‖ := by
    intro hζs
    have hzw_pos : 0 < ‖riemannZeta w‖ := hzw_pos_of_ne hζs
    have hspira := (strict_spira_zeta_amplification_above_oneHundredEightyFour hs0 hhi him).1
    have hgap : 0 < ‖riemannZeta s‖ - κ * ‖riemannZeta w‖ := by
      have hlt : κ * ‖riemannZeta w‖ < (|s.im| / 7) ^ (1 / 2 - s.re) * ‖riemannZeta w‖ :=
        mul_lt_mul_of_pos_right hκ_lt hzw_pos
      linarith
    have hlhs := (((tendsto_emCarrier_zeta hw0 hw_ne1).norm).const_mul κ).add
      (tendsto_emTruncationBound_zero hs0)
    rw [add_zero] at hlhs
    have hdiff := (tendsto_emCarrier_zeta hs0 hs_ne1).norm.sub hlhs
    filter_upwards [hdiff.eventually (Ioi_mem_nhds hgap)] with N hN
    exact sub_pos.mp hN
  have hantip_ex_imp :
      (∃ N : ℕ, 1 ≤ N ∧
        κ * ‖_root_.RHTower.emCarrier N w‖ + emTruncationBound N s <
          ‖_root_.RHTower.emCarrier N s‖) → riemannZeta s ≠ 0 := by
    rintro ⟨N, hN1, hdom⟩
    have hnn : 0 ≤ κ * ‖_root_.RHTower.emCarrier N w‖ := mul_nonneg hκ0 (norm_nonneg _)
    exact _root_.RHTower.zeta_ne_zero_of_em_domination hN1 hs0 hs_ne1 (by unfold emTruncationBound at hdom; linarith)
  refine ⟨⟨fun h => ((eventually_ge_atTop 1).and (hrefl_cof h)).exists,
      fun ⟨N, hN1, hdom⟩ =>
        (left_strict_witness_of_reflected_emCarrier_domination hs0 hhi him hN1 hdom).2.2.1⟩,
    ⟨hrefl_cof, fun hcof =>
      let ⟨N, hN1, hdom⟩ := ((eventually_ge_atTop 1).and hcof).exists
      (left_strict_witness_of_reflected_emCarrier_domination hs0 hhi him hN1 hdom).2.2.1⟩,
    ⟨fun h => ((eventually_ge_atTop 1).and (hantip_cof h)).exists, hantip_ex_imp⟩,
    ⟨hantip_cof, fun hcof => hantip_ex_imp ((eventually_ge_atTop 1).and hcof).exists⟩⟩

/-- **Four-way Stage-3 residual-strip `RiemannHypothesis` equivalence for Route RSD
(`10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`):**
`RiemannHypothesis` is unconditionally equivalent to each of single-cutoff and cofinal
fast-exponent reflected `emCarrier` domination as well as single-cutoff and cofinal reversed
antipodal `emCarrier` domination (`κ = 1`). -/
theorem rh_iff_reflected_and_antipodal_emCarrier_domination_sub_69993_above_184 :
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∃ N : ℕ, 1 ≤ N ∧
          emTruncationBound N (1 - conj s) < ‖_root_.RHTower.emCarrier N (1 - conj s)‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∀ᶠ N : ℕ in atTop,
          emTruncationBound N (1 - conj s) < ‖_root_.RHTower.emCarrier N (1 - conj s)‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∃ N : ℕ, 1 ≤ N ∧
          ‖_root_.RHTower.emCarrier N (1 - conj s)‖ + emTruncationBound N s <
            ‖_root_.RHTower.emCarrier N s‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∀ᶠ N : ℕ in atTop,
          ‖_root_.RHTower.emCarrier N (1 - conj s)‖ + emTruncationBound N s <
            ‖_root_.RHTower.emCarrier N s‖) := by
  have hrh_left : RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| → riemannZeta s ≠ 0 := by
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    constructor
    · intro hRH s hlo hhi _ h0
      have hs0 : 0 < s.re := by linarith
      have hs1 : s.re < 1 := by linarith
      have h1s0 := _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip h0 hs0 hs1
      exact hRH (1 - s) (by simp; linarith) (by simp; linarith) h1s0
    · intro hleft w hw_lo hw_hi hzw
      set s : ℂ := 1 - w
      have hs0 : 0 < s.re := by simp [s]; linarith
      have hs_hi : s.re < 1 / 2 := by simp [s]; linarith
      have hzs : riemannZeta s = 0 :=
        _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hzw
          (by linarith) hw_hi
      by_cases hreg : s.re < 10007 / 80000 ∨ |s.im| ≤ 184
      · rcases hreg with hlt | him
        · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_10007_div_80000
            hs0 hlt hzs
        · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
            hs0 (by linarith) hs_hi.ne him).1 hzs
      · rw [not_or, not_lt, not_le] at hreg
        exact hleft s hreg.1 hs_hi hreg.2 hzs
  have h1_lt : ∀ {s : ℂ}, 0 < s.re → s.re < 1 / 2 → 184 < |s.im| →
      (1 : ℝ) < (|s.im| / 7) ^ (1 / 2 - s.re) := fun hs0 hhi him => by
    obtain ⟨ha, hb, -⟩ := norm_zetaChi_ge_rpow_above_oneHundredEightyFour hs0 hhi him
    exact ha.trans hb
  refine ⟨hrh_left.trans ?_, hrh_left.trans ?_, hrh_left.trans ?_, hrh_left.trans ?_⟩
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => ?_
    exact (antipodal_emCarrier_domination_equivalences_above_184
      (by linarith) hhi him zero_le_one (h1_lt (by linarith) hhi him)).1
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => ?_
    exact (antipodal_emCarrier_domination_equivalences_above_184
      (by linarith) hhi him zero_le_one (h1_lt (by linarith) hhi him)).2.1
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => ?_
    simpa only [one_mul] using (antipodal_emCarrier_domination_equivalences_above_184
      (by linarith) hhi him zero_le_one (h1_lt (by linarith) hhi him)).2.2.1
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => ?_
    simpa only [one_mul] using (antipodal_emCarrier_domination_equivalences_above_184
      (by linarith) hhi him zero_le_one (h1_lt (by linarith) hhi him)).2.2.2

#print axioms rsd_domination_forces_two_le_and_reflected_cap
#print axioms tendsto_norm_dirichletPoly_reflected_div_zero
#print axioms finite_rsd_winning_cutoffs_on_left_strip
#print axioms pos_density_voronin_nonzeros_violating_rsd_through_two
#print axioms left_strict_witness_of_reflected_emCarrier_domination
#print axioms antipodal_emCarrier_domination_equivalences_above_184
#print axioms rh_iff_reflected_and_antipodal_emCarrier_domination_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedDomination
