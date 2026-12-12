import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightGaussianMechanismAndTemperedFirewallFailure
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.MollifiedAlignedCutoffMargin
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AntipodalAmplificationAndMultiPointWitnessExclusion
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage3LeverArmZeroFreeHalfPlane

/-!
# Reflected Sublinear Cross-Height Gaussian Carrier, Scale-Matched Gaussian Möbius Annihilation, and Sublinear `o(U)` High-Ordinate Power Saving

This module fuses Route CHG (`CrossHeightGaussianMechanismAndTemperedFirewallFailure`) with Route
RMV / IMT high-ordinate Möbius mollification (`MollifiedAlignedCutoffMargin`) and Stage-3 strip
narrowing:

1. **Contractive right-strip reflected sublinear Gaussian carrier
   (`reflectedSublinearGaussianCarrier`, `reflectedFullGaussianCarrier`,
   `norm_riemannZeta_sub_zetaChi_mul_conj_le`,
   `exists_reflectedSublinearGaussianCarrier_bound_on_right_strip`)**:
   via `ζ(w) = χ(w) · conj(ζ(1 - conj w))` across `1 / 2 < Re w < 1` (`184 < |Im w|`), reflecting
   any left-strip witness `W` to `χ(w) · conj W` contracts approximation errors by
   `‖χ(w)‖ ≤ (|Im w| / 7)^{-(Re w - 1 / 2)} < 1`, transferring Route CHG's sublinear square-root
   length `L = max 2 ⌈|Im w|^{1 / 2 + η}⌉₊` (`0 < η < 1 / 2`) onto `1 / 2 < Re w ≤ 20999 / 24000`
   with rapid decay `≤ E |Im w|^{-B}` for every `B : ℝ`.

2. **Sublinear `o(U)` high-ordinate Möbius power-saving margin
   (`moebius_powerSaving_sublinear_gaussian_margin`)**:
   in the high-ordinate window `1 / 2 < σ ≤ 69993 / 80000`, `U ≥ U₀(η)`, `M = ⌊U^{1/4}⌋₊`,
   `[T₁, T₂] ⊂ (U/4, U/2)`, multiplying `dirichletSurgPoly M moebiusReal w` by
   `reflectedSublinearGaussianCarrier (max 2 ⌈|Im w|^{1/2 + η}⌉₊) w` achieves uniform strict
   margin `≥ 3 / 10` over its explicit `|ζ|`-free, `‖Q‖`-free zero threshold across all
   `t ∈ [T₁, T₂] \ badSet` using only `M ≤ U^{1/4}` mollifier terms and
   `L(t) ≤ U^{1/2 + η} + 2 = o(U)` Gaussian terms (breaking the linear `U^1` height barrier).

3. **Scale-matched Gaussian Möbius annihilation and Stage-3 sublinear `RH` equivalence
   (`convolvedGaussianDirectSum`, `convolvedGaussianDirectSum_eq_weighted`,
   `convolvedGaussianDirectSum_moebius_eq`, `convolvedGaussianDirectSum_fullMoebius_eq`,
   `rh_iff_sublinear_crossHeight_witness_sub_69993_above_184`)**:
   pre-truncation convolution `∑_{d=1}^M c(d) d^{-s} ∑_{q=1}^{⌊X/d⌋} q^{-s} Φ(q / (x₀ / d))`
   matches the Gaussian scale `q / (x₀ / d) = (d q) / x₀`, annihilating every `2 ≤ n ≤ M`
   identically for `c = moebiusReal` (and collapsing at `M = X` to `Φ(1 / x₀)`), while tightening
   Route CHG's sublinear `RiemannHypothesis` equivalence to `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius

open Complex Filter Set Metric MeasureTheory Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation
open scoped Topology ComplexConjugate BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Contractive Right-Strip Reflected Sublinear Cross-Height Gaussian Carrier -/

/-- Right-strip reflected sublinear cross-height Gaussian carrier of length `L`, built from the
pole-free two-head Gaussian witness at `1 - conj w` and scale `√|Im w|`. -/
def reflectedSublinearGaussianCarrier (L : ℕ) (w : ℂ) : ℂ :=
  _root_.RHTower.zetaChi w *
    conj (crossHeightDirichletWitness (fun _ => 1) (fun _ => 1) 1 1
      (1 - conj w) (Real.sqrt |w.im|) L)

/-- Right-strip reflected full cross-height Gaussian carrier of length `L` (retaining the shifted
pole residue at `1 - conj w` for uniform finite-`L` `r = 1` error bounds). -/
def reflectedFullGaussianCarrier (L : ℕ) (w : ℂ) : ℂ :=
  _root_.RHTower.zetaChi w *
    conj (crossHeightZetaFullWitness (1 - conj w) (Real.sqrt |w.im|) L)

/-- **Exact contractive reflection of left-strip witnesses to the right critical strip:**
for `1 / 2 < Re w < 1`, `184 < |Im w|`, and any complex witness `W`,
`‖ζ(w) - χ(w) · conj W‖ = ‖χ(w)‖ · ‖ζ(1 - conj w) - W‖ ≤ (|Im w| / 7)^{-(Re w - 1/2)} ‖ζ(1 - conj w) - W‖`. -/
theorem norm_riemannZeta_sub_zetaChi_mul_conj_le
    {w : ℂ} (hlo : 1 / 2 < w.re) (hhi : w.re < 1) (him : 184 < |w.im|) (W : ℂ) :
    ‖riemannZeta w - _root_.RHTower.zetaChi w * conj W‖ =
      ‖_root_.RHTower.zetaChi w‖ * ‖riemannZeta (1 - conj w) - W‖ ∧
    ‖riemannZeta w - _root_.RHTower.zetaChi w * conj W‖ ≤
      (|w.im| / 7) ^ (-(w.re - 1 / 2)) * ‖riemannZeta (1 - conj w) - W‖ ∧
    ‖riemannZeta w - _root_.RHTower.zetaChi w * conj W‖ ≤
      ‖riemannZeta (1 - conj w) - W‖ := by
  have hw0 : 0 < w.re := by linarith
  have hw_ne0 : w ≠ 0 := fun h => hw0.ne' (by rw [h, Complex.zero_re])
  have hw_ne1 : w ≠ 1 := fun h => hhi.ne (by rw [h, Complex.one_re])
  have h1w_pos : 0 < (1 - w).re := by simp; linarith
  have hfe := _root_.RHTower.zeta_eq_zetaChi_mul hw_ne0 hw_ne1
    (Complex.Gammaℝ_ne_zero_of_re_pos h1w_pos)
  have h1w_eq : conj (1 - conj w) = 1 - w := by simp
  have hfe_conj : riemannZeta w = _root_.RHTower.zetaChi w * conj (riemannZeta (1 - conj w)) := by
    rw [hfe, ← h1w_eq, riemannZeta_conj]
  have heq : ‖riemannZeta w - _root_.RHTower.zetaChi w * conj W‖ =
      ‖_root_.RHTower.zetaChi w‖ * ‖riemannZeta (1 - conj w) - W‖ := by
    calc ‖riemannZeta w - _root_.RHTower.zetaChi w * conj W‖
        = ‖_root_.RHTower.zetaChi w * conj (riemannZeta (1 - conj w) - W)‖ := by
          rw [hfe_conj, map_sub]; ring_nf
      _ = ‖_root_.RHTower.zetaChi w‖ * ‖riemannZeta (1 - conj w) - W‖ := by
          rw [norm_mul, Complex.norm_conj]
  set s : ℂ := 1 - conj w
  have hs_re : s.re = 1 - w.re := by simp [s]
  have hs_im : |s.im| = |w.im| := by simp [s]
  have h1cs : 1 - conj s = w := by simp [s]
  obtain ⟨-, hchi_le, hchi_lt2, hchi_lt1⟩ :=
    norm_zetaChi_reflected_le_rpow_above_oneHundredEightyFour
      (s := s) (by rw [hs_re]; linarith) (by rw [hs_re]; linarith) (by rw [hs_im]; exact him)
  rw [h1cs] at hchi_le
  rw [hs_im, hs_re, show 1 / 2 - (1 - w.re) = w.re - 1 / 2 by ring] at hchi_le hchi_lt2
  rw [hs_re, show 1 / 2 - (1 - w.re) = w.re - 1 / 2 by ring] at hchi_lt1
  have hrpow_le1 : (|w.im| / 7) ^ (-(w.re - 1 / 2)) ≤ 1 := (hchi_lt2.trans hchi_lt1).le
  have hle1 : ‖riemannZeta w - _root_.RHTower.zetaChi w * conj W‖ ≤
      (|w.im| / 7) ^ (-(w.re - 1 / 2)) * ‖riemannZeta (1 - conj w) - W‖ := by
    rw [heq]
    exact mul_le_mul_of_nonneg_right hchi_le (norm_nonneg _)
  exact ⟨heq, hle1, hle1.trans (mul_le_of_le_one_left (norm_nonneg _) hrpow_le1)⟩

/-- **Sublinear `O(|Im w|^{1/2 + η})` Gaussian approximation across the right critical strip:**
for every `0 < η < 1 / 2` and `B : ℝ`, there exists `E > 0` such that across all
`1 / 2 < Re w ≤ 20999 / 24000` (including the entire Stage-3 residual strip `≤ 69993 / 80000`)
and `184 < |Im w|`, `reflectedSublinearGaussianCarrier (max 2 ⌈|Im w|^{1/2 + η}⌉₊) w`
approximates `ζ(w)` within `(|Im w| / 7)^{-(Re w - 1/2)} E |Im w|^{-B} ≤ E |Im w|^{-B}`. -/
theorem exists_reflectedSublinearGaussianCarrier_bound_on_right_strip
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) (B : ℝ) :
    ∃ E : ℝ, 0 < E ∧
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
        ‖riemannZeta w - reflectedSublinearGaussianCarrier
            (max 2 (Nat.ceil (|w.im| ^ (1 / 2 + η)))) w‖ ≤
          (|w.im| / 7) ^ (-(w.re - 1 / 2)) * (E * |w.im| ^ (-B)) ∧
        ‖riemannZeta w - reflectedSublinearGaussianCarrier
            (max 2 (Nat.ceil (|w.im| ^ (1 / 2 + η)))) w‖ ≤
          E * |w.im| ^ (-B) := by
  obtain ⟨E, hE_pos, hleft⟩ :=
    exists_sublinear_crossHeight_witness_bound_on_remaining_strip
      unitPoleFreeCrossHeightDatum_riemannZeta hη0 hη_half B
  refine ⟨E, hE_pos, fun w hlo hhi him => ?_⟩
  have hw1 : w.re < 1 := by linarith
  set s : ℂ := 1 - conj w
  have hs_lo : 3001 / 24000 ≤ s.re := by simp [s]; linarith
  have hs_hi : s.re < 1 / 2 := by simp [s]; linarith
  have hs_im : |s.im| = |w.im| := by simp [s]
  have hbd_s := hleft s hs_lo hs_hi (by rw [hs_im]; exact him)
  rw [hs_im] at hbd_s
  obtain ⟨-, hc1, _⟩ := norm_riemannZeta_sub_zetaChi_mul_conj_le hlo hw1 him
    (crossHeightDirichletWitness (fun _ => 1) (fun _ => 1) 1 1 s
      (Real.sqrt |w.im|) (max 2 (Nat.ceil (|w.im| ^ (1 / 2 + η)))))
  unfold reflectedSublinearGaussianCarrier
  have hstep1 : ‖riemannZeta w - _root_.RHTower.zetaChi w *
      conj (crossHeightDirichletWitness (fun _ => 1) (fun _ => 1) 1 1 s
        (Real.sqrt |w.im|) (max 2 (Nat.ceil (|w.im| ^ (1 / 2 + η)))))‖ ≤
      (|w.im| / 7) ^ (-(w.re - 1 / 2)) * (E * |w.im| ^ (-B)) :=
    hc1.trans (mul_le_mul_of_nonneg_left hbd_s (by positivity))
  have hrpow_le1 : (|w.im| / 7) ^ (-(w.re - 1 / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  exact ⟨hstep1, hstep1.trans (mul_le_of_le_one_left (by positivity) hrpow_le1)⟩

/-! ### Part 2: Sublinear `o(U)` High-Ordinate Möbius Power-Saving Margin -/

private lemma norm_dirichletSurgPoly_le
    (M : ℕ) {c : ℕ → ℝ} (hc : ∀ d : ℕ, |c d| ≤ 1) {w : ℂ} (hw0 : 0 ≤ w.re) :
    ‖dirichletSurgPoly M c w‖ ≤ (M : ℝ) := by
  unfold dirichletSurgPoly
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  calc ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * (d : ℂ) ^ (-w)‖
      ≤ ∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        have hrp_le1 : (d : ℝ) ^ (-w.re) ≤ 1 := by
          calc (d : ℝ) ^ (-w.re) ≤ (d : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hdr1 (by linarith)
            _ = 1 := Real.rpow_zero _
        nlinarith [hc d, abs_nonneg (c d), Real.rpow_nonneg hd_pos.le (-w.re)]
    _ = (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

/-- **Sublinear `O(U^{1/2 + η}) = o(U)` high-ordinate Möbius power-saving margin:**
for every `0 < η < 1 / 2`, there exist `B_mob > 0`, `E_sub > 0`, and `U₀ ≥ exp 100` such that
across `1 / 2 < σ ≤ 69993 / 80000`, `U ≥ U₀`, `M = ⌊U^{1/4}⌋₊`, and `[T₁, T₂] ⊂ (U/4, U/2)`:
1. both `M ≤ U^{1/4}` and the Gaussian witness length `L(t) = max 2 ⌈t^{1/2 + η}⌉₊ ≤ U^{1/2 + η} + 2`
   are strictly sublinear in `U`,
2. at any zero `ζ(w) = 0`, `‖Q_{M,μ}(w) · reflectedSublinearGaussianCarrier (L t) w‖ ≤ M E_sub t^{-2} ≤ 1 / 10`, and
3. outside `badSet` (measure `≤ 4 B_mob (log U + 2)^5 U^{1 - (σ - 1/2)/5}`),
   `M E_sub t^{-2} + 3 / 10 ≤ 2 / 5 ≤ ‖Q_{M,μ}(w) · reflectedSublinearGaussianCarrier (L t) w‖`
   holds simultaneously across all `t ∈ [T₁, T₂] \ badSet`. -/
theorem moebius_powerSaving_sublinear_gaussian_margin
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ B_mob E_sub U₀ : ℝ, 0 < B_mob ∧ 0 < E_sub ∧ Real.exp 100 ≤ U₀ ∧
      ∀ {σ U T₁ T₂ : ℝ}, 1 / 2 < σ → σ ≤ 69993 / 80000 → U₀ ≤ U →
        U / 4 < T₁ → T₁ ≤ T₂ → T₂ < U / 2 →
        let M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
        let badSet : Set ℝ := {t ∈ Icc T₁ T₂ |
          (1 / 2 : ℝ) < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
            dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖}
        MeasurableSet badSet ∧
        (volume badSet).toReal ≤
          4 * B_mob * (Real.log U + 2) ^ 5 * U ^ (1 - (σ - 1 / 2) / 5) ∧
        (∀ t ∈ Icc T₁ T₂,
          let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
          let L : ℕ := max 2 (Nat.ceil (t ^ (1 / 2 + η)))
          (L : ℝ) ≤ U ^ (1 / 2 + η) + 2 ∧
          (M : ℝ) * E_sub * t ^ (-2 : ℝ) ≤ 1 / 10 ∧
          (riemannZeta w = 0 →
            ‖dirichletSurgPoly M moebiusReal w *
              reflectedSublinearGaussianCarrier L w‖ ≤ (M : ℝ) * E_sub * t ^ (-2 : ℝ))) ∧
        (∀ t ∈ Icc T₁ T₂ \ badSet,
          let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
          let L : ℕ := max 2 (Nat.ceil (t ^ (1 / 2 + η)))
          (2 / 5 : ℝ) ≤
            ‖dirichletSurgPoly M moebiusReal w * reflectedSublinearGaussianCarrier L w‖ ∧
          (M : ℝ) * E_sub * t ^ (-2 : ℝ) + 3 / 10 ≤
            ‖dirichletSurgPoly M moebiusReal w * reflectedSublinearGaussianCarrier L w‖) := by
  obtain ⟨B_mob, hB_pos, hmob⟩ := moebius_mollifier_powerSaving_highOrdinate_margin
  obtain ⟨E_sub, hE_pos, hsub⟩ :=
    exists_reflectedSublinearGaussianCarrier_bound_on_right_strip hη0 hη_half (2 : ℝ)
  set U₀ : ℝ := max (Real.exp 100) (160 * E_sub)
  refine ⟨B_mob, E_sub, U₀, hB_pos, hE_pos, le_max_left _ _,
    fun {σ U T₁ T₂} hσ hσ_hi hU hT₁ hT hT₂ => ?_⟩
  have hU_exp : Real.exp 100 ≤ U := (le_max_left _ _).trans hU
  have hU_E : 160 * E_sub ≤ U := (le_max_right _ _).trans hU
  have hσ1 : σ ≤ 1 := by linarith
  obtain ⟨-, hmeas, hvol, _⟩ := hmob hσ hσ1 hU_exp hT₁ hT hT₂
  set M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
  have hU_big : (1000 : ℝ) ≤ U := by
    have he10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have hp4 : (11 : ℝ) ^ 4 ≤ (Real.exp 10) ^ 4 := pow_le_pow_left₀ (by norm_num) he10 4
    rw [← Real.exp_nat_mul] at hp4
    have he100 : Real.exp ((4 : ℕ) * 10) ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    have h11 : (1000 : ℝ) ≤ (11 : ℝ) ^ 4 := by norm_num
    linarith
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hpt_err : ∀ t ∈ Icc T₁ T₂,
      let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      let L : ℕ := max 2 (Nat.ceil (t ^ (1 / 2 + η)))
      (L : ℝ) ≤ U ^ (1 / 2 + η) + 2 ∧
      (M : ℝ) * E_sub * t ^ (-2 : ℝ) ≤ 1 / 10 ∧
      ‖dirichletSurgPoly M moebiusReal w * reflectedSublinearGaussianCarrier L w -
          dirichletSurgPoly M moebiusReal w * riemannZeta w‖ ≤
        (M : ℝ) * E_sub * t ^ (-2 : ℝ) := by
    intro t ht
    dsimp only
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    set L : ℕ := max 2 (Nat.ceil (t ^ (1 / 2 + η)))
    have ht_lo : U / 4 < t := lt_of_lt_of_le hT₁ ht.1
    have ht_hi : t < U / 2 := lt_of_le_of_lt ht.2 hT₂
    have ht_pos : 0 < t := by linarith
    have hw_re : w.re = σ := by simp [w]
    have hw_im : |w.im| = t := by
      have him : w.im = t := by simp [w]
      rw [him, abs_of_pos ht_pos]
    have hL_le : (L : ℝ) ≤ U ^ (1 / 2 + η) + 2 := by
      have h1 : (Nat.ceil (t ^ (1 / 2 + η)) : ℝ) ≤ t ^ (1 / 2 + η) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : t ^ (1 / 2 + η) ≤ U ^ (1 / 2 + η) :=
        Real.rpow_le_rpow ht_pos.le (by linarith) (by linarith)
      have hmax : (L : ℝ) = max (2 : ℝ) (Nat.ceil (t ^ (1 / 2 + η)) : ℝ) := by
        dsimp only [L]; push_cast; rfl
      rw [hmax]
      exact max_le (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ U) (1 / 2 + η)]) (by linarith)
    have hthr_le : (M : ℝ) * E_sub * t ^ (-2 : ℝ) ≤ 1 / 10 := by
      have hM_le : (M : ℝ) ≤ U ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      have ht_neg2 : t ^ (-2 : ℝ) ≤ (U / 4) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) ht_lo.le (by norm_num)
      have hU4_eq : (U / 4) ^ (-2 : ℝ) = 16 * U ^ (-2 : ℝ) := by
        rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv]
        have h4 : ((4 : ℝ) ^ (-2 : ℝ))⁻¹ = 16 := by
          rw [Real.rpow_neg (by norm_num), inv_inv,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        rw [h4]; ring
      have hU_rpow : U ^ (1 / 4 : ℝ) * U ^ (-2 : ℝ) ≤ U⁻¹ := by
        rw [← Real.rpow_add (by linarith : 0 < U), ← Real.rpow_neg_one U]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc (M : ℝ) * E_sub * t ^ (-2 : ℝ)
          ≤ U ^ (1 / 4 : ℝ) * E_sub * (16 * U ^ (-2 : ℝ)) := by
            rw [← hU4_eq]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hM_le hE_pos.le) ht_neg2
              (Real.rpow_nonneg ht_pos.le _) (by positivity)
        _ = 16 * E_sub * (U ^ (1 / 4 : ℝ) * U ^ (-2 : ℝ)) := by ring
        _ ≤ 16 * E_sub * U⁻¹ := mul_le_mul_of_nonneg_left hU_rpow (by positivity)
        _ ≤ 1 / 10 := by
            rw [ ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
    have hbd_w := (hsub w (by rw [hw_re]; exact hσ)
      (by rw [hw_re]; linarith) (by rw [hw_im]; linarith)).2
    rw [hw_im] at hbd_w
    have hQ_le : ‖dirichletSurgPoly M moebiusReal w‖ ≤ (M : ℝ) :=
      norm_dirichletSurgPoly_le M habs_mob (by rw [hw_re]; linarith)
    have hprod_err :
        ‖dirichletSurgPoly M moebiusReal w * reflectedSublinearGaussianCarrier L w -
            dirichletSurgPoly M moebiusReal w * riemannZeta w‖ ≤
          (M : ℝ) * E_sub * t ^ (-2 : ℝ) := by
      rw [← mul_sub, norm_mul, norm_sub_rev]
      calc ‖dirichletSurgPoly M moebiusReal w‖ *
              ‖riemannZeta w - reflectedSublinearGaussianCarrier L w‖
          ≤ (M : ℝ) * (E_sub * t ^ (-2 : ℝ)) :=
            mul_le_mul hQ_le hbd_w (norm_nonneg _) (Nat.cast_nonneg M)
        _ = (M : ℝ) * E_sub * t ^ (-2 : ℝ) := by ring
    exact ⟨hL_le, hthr_le, hprod_err⟩
  refine ⟨hmeas, hvol, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hL_le, hthr_le, hprod_err⟩ := hpt_err t ht
    refine ⟨hL_le, hthr_le, fun hζ => ?_⟩
    simpa only [hζ, mul_zero, sub_zero] using hprod_err
  · obtain ⟨-, hthr_le, hprod_err⟩ := hpt_err t ht.1
    dsimp only
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    set L : ℕ := max 2 (Nat.ceil (t ^ (1 / 2 + η)))
    have hnot_bad : ¬ ((1 / 2 : ℝ) <
        ‖riemannZeta w * dirichletSurgPoly M moebiusReal w - 1‖) := fun hgt =>
      ht.2 ⟨ht.1, hgt⟩
    have hmol_close : ‖dirichletSurgPoly M moebiusReal w * riemannZeta w - 1‖ ≤ 1 / 2 := by
      rw [mul_comm]; exact not_lt.mp hnot_bad
    have hmol_ge : (1 / 2 : ℝ) ≤ ‖dirichletSurgPoly M moebiusReal w * riemannZeta w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (dirichletSurgPoly M moebiusReal w * riemannZeta w)
      rw [norm_sub_rev, norm_one] at h
      linarith
    have hcarrier_ge : (2 / 5 : ℝ) ≤
        ‖dirichletSurgPoly M moebiusReal w * reflectedSublinearGaussianCarrier L w‖ := by
      have h := norm_sub_norm_le
        (dirichletSurgPoly M moebiusReal w * riemannZeta w)
        (dirichletSurgPoly M moebiusReal w * reflectedSublinearGaussianCarrier L w)
      rw [norm_sub_rev] at h
      linarith
    exact ⟨hcarrier_ge, by linarith⟩

/-! ### Part 3: Scale-Matched Gaussian Möbius Annihilation and Stage-3 Sublinear `RH` Equivalence -/

/-- Pre-truncation scale-matched Gaussian direct convolution
`∑_{d=1}^M c(d) d^{-s} ∑_{q=1}^{⌊X / d⌋} q^{-s} smoothAFECutoff (q / (x₀ / d))`. -/
def convolvedGaussianDirectSum (M : ℕ) (c : ℕ → ℝ) (x₀ : ℝ) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 M,
    (c d : ℂ) * (d : ℂ) ^ (-s) *
      ∑ q ∈ Finset.Icc 1 (X / d),
        (q : ℂ) ^ (-s) * _root_.RHTower.smoothAFECutoff ((q : ℝ) / (x₀ / (d : ℝ)))

/-- **Exact scale-matched Gaussian convolution identity:** scaling the inner Gaussian cutoff as
`x_d = x₀ / d` aligns `(q : ℝ) / (x₀ / d) = (d * q) / x₀`, collapsing `convolvedGaussianDirectSum`
into the single length-`X` `dirichletSurgWeight M c`-weighted Gaussian sum. -/
theorem convolvedGaussianDirectSum_eq_weighted
    (M : ℕ) (c : ℕ → ℝ) (x₀ : ℝ) (X : ℕ) (s : ℂ) :
    convolvedGaussianDirectSum M c x₀ X s =
      ∑ n ∈ Finset.Icc 1 X,
        (dirichletSurgWeight M c n : ℂ) * (n : ℂ) ^ (-s) *
          _root_.RHTower.smoothAFECutoff ((n : ℝ) / x₀) := by
  unfold convolvedGaussianDirectSum dirichletSurgWeight
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [Finset.mul_sum]
  have hite : ∀ n : ℕ,
      ((if d ∣ n then c d else 0 : ℝ) : ℂ) * (n : ℂ) ^ (-s) *
        _root_.RHTower.smoothAFECutoff ((n : ℝ) / x₀) =
      if d ∣ n then
        (c d : ℂ) * (n : ℂ) ^ (-s) * _root_.RHTower.smoothAFECutoff ((n : ℝ) / x₀)
      else 0 := fun n => by split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => d * q) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq1, hqX⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hq1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hqX⟩, dvd_mul_right d q⟩
  · intro n hn
    obtain ⟨hn_mem, hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_mem
    rcases hdn with ⟨q, rfl⟩
    have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | hq0 <;> [simp at hn1; exact hq0]
    rw [Nat.mul_div_right q hd_pos]
    exact Finset.mem_Icc.mpr ⟨hq1, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnX)⟩
  · intro q _; exact Nat.mul_div_right q hd_pos
  · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro q _
    have hcpow : ((d * q : ℕ) : ℂ) ^ (-s) = (d : ℂ) ^ (-s) * (q : ℂ) ^ (-s) := by
      rw [Nat.cast_mul, show (d : ℂ) * (q : ℂ) = ((d : ℝ) : ℂ) * ((q : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg q)]
      simp
    have hscale : (q : ℝ) / (x₀ / (d : ℝ)) = ((d * q : ℕ) : ℝ) / x₀ := by
      rw [div_div_eq_mul_div, mul_comm (q : ℝ) (d : ℝ), Nat.cast_mul]
    rw [hcpow, hscale]
    ring

/-- **Exact sub-horizon sharp-Möbius annihilation inside Gaussian-smoothed sums (`1 ≤ M ≤ X`):**
every integer `2 ≤ n ≤ M` vanishes identically from `convolvedGaussianDirectSum M moebiusReal x₀ X s`. -/
theorem convolvedGaussianDirectSum_moebius_eq
    {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M ≤ X) (x₀ : ℝ) (s : ℂ) :
    convolvedGaussianDirectSum M moebiusReal x₀ X s =
      _root_.RHTower.smoothAFECutoff (1 / x₀) +
        ∑ n ∈ Finset.Icc (M + 1) X,
          (dirichletSurgWeight M moebiusReal n : ℂ) * (n : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff ((n : ℝ) / x₀) := by
  rw [convolvedGaussianDirectSum_eq_weighted]
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 M ∪ Finset.Icc (M + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp [dirichletSurgWeight_moebiusReal_of_le le_rfl hM1]
  · intro n hn hn1
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    rw [dirichletSurgWeight_moebiusReal_of_le hn_lo hn_hi, if_neg hn1]
    simp
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩) hnot

/-- **Full-`X` Gaussian Möbius collapse (`M = X ≥ 1`):**
at `M = X`, every `2 ≤ n ≤ X` vanishes identically, collapsing `convolvedGaussianDirectSum X moebiusReal x₀ X s`
to the single `n = 1` Gaussian reading `smoothAFECutoff (1 / x₀)`. -/
theorem convolvedGaussianDirectSum_fullMoebius_eq
    {X : ℕ} (hX1 : 1 ≤ X) (x₀ : ℝ) (s : ℂ) :
    convolvedGaussianDirectSum X moebiusReal x₀ X s =
      _root_.RHTower.smoothAFECutoff (1 / x₀) := by
  rw [convolvedGaussianDirectSum_moebius_eq hX1 le_rfl x₀ s]
  have hempty : Finset.Icc (X + 1) X = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.sum_empty, add_zero]

/-- **Stage-3 residual-strip sublinear cross-height `RiemannHypothesis` equivalences
(`10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|` and `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`):**
tightens Route CHG's sublinear square-root-length `RiemannHypothesis` equivalence to the Stage-3
strip on both the left strip (`crossHeightZetaFullWitness`) and the contractive right strip
(`reflectedFullGaussianCarrier`). -/
theorem rh_iff_sublinear_crossHeight_witness_sub_69993_above_184
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ C_dir K_dual : ℝ, 0 < C_dir ∧ 0 < K_dual ∧
      (RiemannHypothesis ↔
        ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
          ∃ L : ℕ, max 2 (Nat.ceil (|s.im| ^ (1 / 2 + η))) ≤ L ∧
            C_dir * |s.im| * (L : ℝ) ^ (-(1 + s.re)) +
              K_dual * |s.im|⁻¹ * (1 + |s.im|) ^ ((5 / 2 : ℝ) - s.re) * (L : ℝ) ^ (s.re - 2) <
              ‖crossHeightZetaFullWitness s (Real.sqrt |s.im|) L‖) ∧
      (RiemannHypothesis ↔
        ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
          ∃ L : ℕ, max 2 (Nat.ceil (|w.im| ^ (1 / 2 + η))) ≤ L ∧
            (|w.im| / 7) ^ (-(w.re - 1 / 2)) *
              (C_dir * |w.im| * (L : ℝ) ^ (-(2 - w.re)) +
                K_dual * |w.im|⁻¹ * (1 + |w.im|) ^ ((3 / 2 : ℝ) + w.re) *
                  (L : ℝ) ^ (-(1 + w.re))) <
              ‖reflectedFullGaussianCarrier L w‖) := by
  obtain ⟨C_dir, K_dual, hC_pos, hK_pos, htail, hrh_chg⟩ :=
    rh_iff_sublinear_crossHeight_witness_on_remaining_strip hη0 hη_half
  refine ⟨C_dir, K_dual, hC_pos, hK_pos, ?_, ?_⟩
  · constructor
    · intro hRH s hlo hhi him
      exact hrh_chg.mp hRH s (by linarith) hhi him
    · intro hwit
      rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
      intro w hw_lo hw_hi hzw
      set s : ℂ := 1 - w
      have hs0 : 0 < s.re := by simp [s]; linarith
      have hs_hi : s.re < 1 / 2 := by simp [s]; linarith
      have hzs : riemannZeta s = 0 :=
        _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hzw (by linarith) hw_hi
      by_cases hreg : s.re < 10007 / 80000 ∨ |s.im| ≤ 184
      · rcases hreg with hlt | him
        · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_10007_div_80000
            hs0 hlt hzs
        · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
            hs0 (by linarith) hs_hi.ne him).1 hzs
      · rw [not_or, not_lt, not_le] at hreg
        obtain ⟨L, hL_ge, hstrict⟩ := hwit s hreg.1 hs_hi hreg.2
        have hL1 : 1 ≤ L := (by omega : 1 ≤ 2).trans ((le_max_left _ _).trans hL_ge)
        have hbd := htail s (by linarith) hs_hi hreg.2 L hL1
        rw [hzs, zero_sub, norm_neg] at hbd
        linarith
  · constructor
    · intro hRH w hlo hhi him
      set s : ℂ := 1 - conj w
      have hs_lo : 3001 / 24000 ≤ s.re := by simp [s]; linarith
      have hs_hi : s.re < 1 / 2 := by simp [s]; linarith
      have hs_im : |s.im| = |w.im| := by simp [s]
      have hw1 : w.re < 1 := by linarith
      have hζw : riemannZeta w ≠ 0 :=
        (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
          w hlo hw1
      have hzw_pos : 0 < ‖riemannZeta w‖ := norm_pos_iff.mpr hζw
      have herr_lim : Tendsto
          (fun L' : ℕ =>
            (|w.im| / 7) ^ (-(w.re - 1 / 2)) *
              (C_dir * |w.im| * (L' : ℝ) ^ (-(2 - w.re)) +
                K_dual * |w.im|⁻¹ * (1 + |w.im|) ^ ((3 / 2 : ℝ) + w.re) *
                  (L' : ℝ) ^ (-(1 + w.re))))
          atTop (𝓝 0) := by
        have hg1 : 0 < 2 - w.re := by linarith
        have hg2 : 0 < 1 + w.re := by linarith
        have hm1 := (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hg1).const_mul
          (C_dir * |w.im|)
        have hm2 := (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hg2).const_mul
          (K_dual * |w.im|⁻¹ * (1 + |w.im|) ^ ((3 / 2 : ℝ) + w.re))
        rw [mul_zero] at hm1 hm2
        have hsum := (hm1.add hm2).const_mul ((|w.im| / 7) ^ (-(w.re - 1 / 2)))
        rwa [add_zero, mul_zero] at hsum
      obtain ⟨L₀, hL₀_ge, hL₀_lt⟩ :=
        ((eventually_ge_atTop (max 2 (Nat.ceil (|w.im| ^ (1 / 2 + η))))).and
          (herr_lim.eventually (Iio_mem_nhds (half_pos hzw_pos)))).exists
      refine ⟨L₀, hL₀_ge, ?_⟩
      have hL₀1 : 1 ≤ L₀ := (by omega : 1 ≤ 2).trans ((le_max_left _ _).trans hL₀_ge)
      have hbd_s := htail s hs_lo hs_hi (by rw [hs_im]; exact him) L₀ hL₀1
      have hs_re : s.re = 1 - w.re := by simp [s]
      rw [hs_im, hs_re, show -(1 + (1 - w.re)) = -(2 - w.re) by ring,
        show (5 / 2 : ℝ) - (1 - w.re) = (3 / 2 : ℝ) + w.re by ring,
        show (1 - w.re) - 2 = -(1 + w.re) by ring] at hbd_s
      have hrefl := (norm_riemannZeta_sub_zetaChi_mul_conj_le hlo hw1 him
        (crossHeightZetaFullWitness s (Real.sqrt |w.im|) L₀)).2.1
      unfold reflectedFullGaussianCarrier
      have hbd_w : ‖riemannZeta w - _root_.RHTower.zetaChi w *
          conj (crossHeightZetaFullWitness s (Real.sqrt |w.im|) L₀)‖ ≤
          (|w.im| / 7) ^ (-(w.re - 1 / 2)) *
            (C_dir * |w.im| * (L₀ : ℝ) ^ (-(2 - w.re)) +
              K_dual * |w.im|⁻¹ * (1 + |w.im|) ^ ((3 / 2 : ℝ) + w.re) *
                (L₀ : ℝ) ^ (-(1 + w.re))) :=
        hrefl.trans (mul_le_mul_of_nonneg_left hbd_s (by positivity))
      have htri := norm_sub_norm_le (riemannZeta w)
        (_root_.RHTower.zetaChi w * conj (crossHeightZetaFullWitness s (Real.sqrt |w.im|) L₀))
      linarith
    · intro hwit
      rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
      intro w hw_lo hw_hi hzw
      by_cases hreg : 69993 / 80000 < w.re ∨ |w.im| ≤ 184
      · rcases hreg with hgt | him
        · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
            hgt hzw
        · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
            (by linarith) hw_hi (by linarith) him).1 hzw
      · rw [not_or, not_lt, not_le] at hreg
        obtain ⟨L, hL_ge, hstrict⟩ := hwit w hw_lo hreg.1 hreg.2
        have hL1 : 1 ≤ L := (by omega : 1 ≤ 2).trans ((le_max_left _ _).trans hL_ge)
        set s : ℂ := 1 - conj w
        have hs_lo : 3001 / 24000 ≤ s.re := by simp [s]; linarith
        have hs_hi : s.re < 1 / 2 := by simp [s]; linarith
        have hs_im : |s.im| = |w.im| := by simp [s]
        have hs_re : s.re = 1 - w.re := by simp [s]
        have hbd_s := htail s hs_lo hs_hi (by rw [hs_im]; exact hreg.2) L hL1
        rw [hs_im, hs_re, show -(1 + (1 - w.re)) = -(2 - w.re) by ring,
          show (5 / 2 : ℝ) - (1 - w.re) = (3 / 2 : ℝ) + w.re by ring,
          show (1 - w.re) - 2 = -(1 + w.re) by ring] at hbd_s
        have hrefl := (norm_riemannZeta_sub_zetaChi_mul_conj_le hw_lo hw_hi hreg.2
          (crossHeightZetaFullWitness s (Real.sqrt |w.im|) L)).2.1
        unfold reflectedFullGaussianCarrier at hstrict
        have hbd_w := hrefl.trans (mul_le_mul_of_nonneg_left hbd_s (by positivity))
        rw [hzw, zero_sub, norm_neg] at hbd_w
        linarith

#print axioms norm_riemannZeta_sub_zetaChi_mul_conj_le
#print axioms exists_reflectedSublinearGaussianCarrier_bound_on_right_strip
#print axioms moebius_powerSaving_sublinear_gaussian_margin
#print axioms convolvedGaussianDirectSum_eq_weighted
#print axioms convolvedGaussianDirectSum_moebius_eq
#print axioms convolvedGaussianDirectSum_fullMoebius_eq
#print axioms rh_iff_sublinear_crossHeight_witness_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius
