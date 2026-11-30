import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage1ParentPoissonEnergy
import GaloisForLFunctions.MetaplecticMobiusDescent.Hecke.Stage2BudgetCertificates

/-!
# Multi-stage decoupled dual sixth-power-free factored `L²` energy

Generalizes the unpunctured sixth-power-free factored `L²` bound of `Stage1ParentPoissonEnergy`
from the fixed single-stage parameters `(d_outer ≥ 1/2, ν₀ = 11/25, r ∈ [17/25, 19/26])` to an
arbitrary validated stage `S : StageStepSpec` (`StageStepValid S`) with `d_outer ∈ [S.d_lo, 5/6]`
(`8/25 ≤ S.d_lo`), `r ∈ [S.r_lo, S.r_top]`, `ν ∈ [S.nu_lo, 3/4]` (`2/5 ≤ S.nu_lo`), and tiny-bin
radius `ell ∈ [0, 1/125]`:

1. **`EnvDeletedSourceEnergy`:** Stage-recursive interface for `deletedSelectedSource` `L²` energy
   under an inverse-marked width envelope `env` on `[r_lo, 457/625]` and `d_inner ∈ [d_lo, 5/6]`.
   When invoked at `U_H = U ^ H_free` and `d_inner = d_outer * H_free`, the inner dual height scale
   `U_H ^ (3 / (2 * d_inner))` equals the outer scale `U ^ (3 / (2 * d_outer))` identically.
2. **Wide-`d` and `ν ≥ 2/5` bridges (`uncalibrated_subset_slot_row_count_wide`,
   `dual_ray_prime_bin_supply_wide`, `dual_livePrimes_disjoint_eventually_wide`,
   `dual_case3_pointwise_polynomial_bound_wide`):** Extend subset-slot row counting to
   `2/5 ≤ 2*a - 1 ≤ 3/4` and ray/polynomial bounds to `8/25 ≤ d_outer ≤ 5/6` and
   `5/100 ≤ H_free ≤ 1`.
3. **Stage-step Case 2, Case 3, and master factored energy (`dual_case2_bin_bound_step`,
   `dual_case3_bin_bound_step`, `dual_sixth_free_factored_energy_step`):** Dispatches Case 2
   between `EnvDeletedSourceEnergy` (when `S.is_higher = true`, `4/5 ≤ H_free`, and
   `r_act / H_free ∈ [S.r_prev_lo, 457/625]`) and Stage-0 `deleted_source_energy` via
   `StageStepValid.case2_prev_keep_bound` and `StageStepValid.case2_stage0_keep_bound`, and bounds
   Case 3 via `StageStepValid.convex_slot_supply_with_ell` and
   `StageStepValid.convex_large_value_with_ell`.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped BigOperators Classical Topology ContDiff SchwartzMap FourierTransform ComplexConjugate

namespace GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein

namespace Stage2ParentPoissonEnergy

open Eisenstein CubicJacobi CubicRamified CompletedGauss CanonicalRowCompletion SchwartzPlanePoisson
open CubicSieve CenteredMomentFourier
open FirstPassCubeLabels SecondPassArithmetic CanonicalQuadraticSieve
open InverseInitialRayAttachment InverseFirstRayAttachment InverseMoment
open InverseSecondPrincipalCaller InverseFirstPriorityParents InversePrioritySecondSource
open InversePrincipalEnergy UniqueFactorizationMonoid
open InverseInitialArithmetic RayFourExpansion
open CanonicalCoefficientClass IdealDivisorBound
open HeckeFamily HeckeDyadic HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open ProbeHighRowFamily ProbeFinalAssembly ProbeFinalAssemblyCertifiedBands Parameters
open HeckeDetectorRawFiber HeckeDetectorFiberPartition HeckeDetectorBatch
open HeckeDetectorSupportedWitness HeckeDetectorWitnessRows HeckeDetectorPhysicalSelection
open HeckeDetectorAmplitudeFirst HeckeDetectorRowCount HeckeDetectorRowwisePolynomial
open HeckeDetectorClassBudget HeckeDetectorCoefficientTransfer HeckePrimeRay
open DetectorDictionaryInverseRawInput DetectorDictionaryInverseRawInitialGates
open DetectorDictionaryInverseRawReference DetectorDictionaryInverseMarkedReference
open DetectorDictionaryInverseMarkedPhysicalRows InverseInitialMarkedDictionary
open InverseInitialDetectorSource InverseInitialPhysicalSlots InverseInitialExcludedPool
open JointLogSeparation Stage1CubeBins Stage1DualRowMoments Stage1ReciprocityAndUnpuncture
open Stage1DualSixthFreeEnergy Stage1ParentPoissonEnergy
open SubSevenEighthsHighTransport SubSevenEighthsZeroFree
open GaloisForLFunctions.FamilyContinuationTheory
open GaloisForLFunctions.FamilyContinuationTheory.Budget

local notation "O" => Eisenstein.O

/-! ### Part I: Stage-recursive `deletedSelectedSource` interface and `ν ≥ 2/5` row count -/

/-- Recursive `deletedSelectedSource` `L²` bound under an inverse-marked slot envelope `env` across
`d_inner ∈ [d_lo, 5/6]` and `r_orig_in ∈ [r_lo, 457/625]`, with error exponent `m_err * D_dual.t`. -/
def EnvDeletedSourceEnergy {Δ Δ_dual : ℝ} (D : Parameters.HighData Δ)
    (D_dual : Parameters.HighData Δ_dual) (F_dual : ProbeFinalAssembly.SourceData D_dual)
    (d_lo r_lo : ℝ) (env : ℝ → ℝ) (m_err : ℝ) : Prop :=
  ∀ (W : ℝ → ℂ) {ao bo : ℝ}, 0 < ao → ao ≤ bo →
    Function.support W ⊆ Set.Icc ao bo → ContDiff ℝ ∞ W →
    ∃ (τ_prev : ℝ) (deg_del : ℕ), 0 < τ_prev ∧ 2 * τ_prev ≤ D_dual.t ∧
      ∀ data : RowData, ∃ C_del U_del : ℝ, 0 < C_del ∧ 1 < U_del ∧
        ∀ U : ℝ, U_del ≤ U →
        ∀ {d_inner r_orig_in : ℝ},
          d_lo ≤ d_inner → d_inner ≤ 5 / 6 →
          r_lo ≤ r_orig_in → r_orig_in ≤ 457 / 625 →
        ∀ (selected : Finset (Fin D.N)),
          (∑ j ∈ selected, D.ell j / d_inner) ≤ env r_orig_in →
        let ell_sel : ↥selected → ℝ := fun s => D.ell s.val / d_inner
        let Z_dual : ℝ := U ^ (3 / (2 * d_inner))
        (((Finset.univ : Finset ↥selected) : Set ↥selected).PairwiseDisjoint
          (fun s : ↥selected =>
            InverseInitialPhysicalSlots.livePrimes F_dual.modulus ⊤ F_dual.W 2 (U ^ (ell_sel s)))) →
        (∀ j ∈ selected, ((deletedBase data).modulus.absNorm : ℝ) < U ^ (D.ell j / d_inner)) →
        ∀ (ζ_base : ℂ), ζ_base.re = 17 / 50 → |ζ_base.im| ≤ (1 / 2 : ℝ) * Z_dual ^ τ_prev →
        ∀ j_div ∈ idealDivisors (∏ P ∈ excluded data, P),
        ∀ rows : Finset O, (∀ u ∈ rows, ‖ringComplex u‖ ^ 2 ≤ U) →
        ∀ θ : ℝ,
          (∑ u ∈ rows, ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest W θ)
            (fun _ => F_dual.W) U (shiftedExponent data U r_orig_in j_div) 0 0 bo
            (fun _ => 2) ell_sel (fun _ => ζ_base) u‖ ^ 2) ≤
            C_del * U ^ (1 + m_err * D_dual.t) * ((1 + ‖θ‖) ^ deg_del) ^ 2

private lemma batch_fiber_rows_subset_wide {M : Ideal O} {H : Subgroup (O ⧸ M)ˣ} {Label Slot : Type*}
    {U a ε tstar T allowance : ℝ} {i : ℕ}
    (B : Batch M H Label Slot U a ε tstar T allowance i)
    (bin : B.Bin) (j : Label) (J K : Fin (dyadicLength U))
    (hne : (B.fiberRows bin j J K).Nonempty) :
    (B.fiber bin j J K hne).rows ⊆ B.rows :=
  Finset.filter_subset _ B.rows

private lemma batch_const_card_bound_wide {M : Ideal O} {H : Subgroup (O ⧸ M)ˣ}
    {Label : Type} [Fintype Label] {Slot : Type} {U a ε tstar T allowance : ℝ} {i : ℕ}
    (B : Batch M H Label Slot U a ε tstar T allowance i)
    (C e : ℝ) (hC : 0 ≤ C) (hU : 0 < U)
    (hfiber : ∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
      ((B.fiber bin j J K hne).rows.card : ℝ) ≤ C * U ^ e) :
    (B.rows.card : ℝ) ≤
      (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 * C * (Fintype.card B.Bin : ℝ) * U ^ e := by
  have hb := B.card_bound C (fun _ => e) hC hU hfiber
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hb

private lemma subset_no_slot_inverse_loss_wide (r a ε t : ℝ)
    (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    HeckeInverseAmplification.sourceExponent r - (2 * a - 1) * r + 2 * ε + t ≤
      max 1 ((1 + 5 * r) / 6) - (2 * a - 1) * r + (160 * ε + 4 * t + subDelta) := by
  have hsrc : HeckeInverseAmplification.sourceExponent r = max 1 ((1 + 5 * r) / 6) := rfl
  rw [hsrc]
  linarith [subDelta_pos]

private lemma subset_no_slot_plain_loss_wide (m a ε t : ℝ)
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (hm : m ≤ 1 / 2 + 75 * ε) :
    max 1 (2 * m) - 2 * (2 * a - 1) * m + 4 * ε + t ≤
      1 - 2 * (2 * a - 1) * m + (160 * ε + 4 * t + subDelta) := by
  have hmax_m : max 1 (2 * m) ≤ 1 + 150 * ε := max_le (by linarith) (by linarith)
  linarith [subDelta_pos]

private lemma subset_inverse_marked_loss_wide (r a x_rem q_rem ε t : ℝ)
    (hqx : (2 * a - 1) * x_rem = q_rem)
    (_hδ0 : 0 ≤ 2 * a - 1) (hδ1 : 2 * a - 1 ≤ 3 / 4)
    (_hx0 : 0 ≤ x_rem) (hx1 : x_rem ≤ 1 / 2)
    (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    1 - (2 * a - 1) * r - 2 * q_rem * ((1 - r) / 2 - t) + 2 * ε + (2 * a - 1) * t + t ≤
      inverseExponent (2 * a - 1) x_rem r + (160 * ε + 4 * t + subDelta) := by
  unfold inverseExponent
  rw [← hqx]
  have hid : 1 - (2 * a - 1) * r - 2 * ((2 * a - 1) * x_rem) * ((1 - r) / 2 - t) =
      1 - (2 * a - 1) * (x_rem + (1 - x_rem) * r) + 2 * ((2 * a - 1) * x_rem) * t := by ring
  have h2qx : 2 * ((2 * a - 1) * x_rem) ≤ 1 := by nlinarith
  have ht_mul : 2 * ((2 * a - 1) * x_rem) * t ≤ t :=
    (mul_le_mul_of_nonneg_right h2qx ht).trans_eq (one_mul t)
  have hat : (2 * a - 1) * t ≤ t := mul_le_of_le_one_left ht (by linarith)
  linarith [hid, ht_mul, hat, subDelta_pos]

private lemma subset_plain_marked_loss_wide (m a x_rem q_rem z_req ε t : ℝ)
    (hqx : (2 * a - 1) * x_rem = q_rem)
    (hδ0 : 0 ≤ 2 * a - 1) (hδ1 : 2 * a - 1 ≤ 3 / 4)
    (hx0 : 0 ≤ x_rem) (hx1 : x_rem ≤ 1 / 2)
    (_hm0 : 0 ≤ m) (hm1 : m < 1 / 2)
    (hz_lb : (1 - 2 * m) / (9 / 2 + 12 * subDelta) - t ≤ z_req)
    (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    1 - 2 * (2 * a - 1) * m - 2 * q_rem * z_req + 4 * ε + (2 * a - 1) * t + t ≤
      1 - 2 * (2 * a - 1) * m - 2 * ((2 * a - 1) * x_rem) * (1 - 2 * m) / (9 / 2) +
        (160 * ε + 4 * t + subDelta) := by
  rw [← hqx]
  have hden_pos : 0 < 9 / 2 + 12 * subDelta := by have := subDelta_pos; linarith
  have h12m_pos : 0 ≤ 1 - 2 * m := by linarith
  have h12m_le1 : 1 - 2 * m ≤ 1 := by linarith
  have hgap_Δ : (1 - 2 * m) / (9 / 2) - (1 - 2 * m) / (9 / 2 + 12 * subDelta) ≤ subDelta := by
    rw [div_sub_div _ _ (by norm_num : (9 / 2 : ℝ) ≠ 0) hden_pos.ne',
      div_le_iff₀ (mul_pos (by norm_num) hden_pos)]
    have := subDelta_pos
    nlinarith
  have h2qx_nn : 0 ≤ 2 * ((2 * a - 1) * x_rem) := mul_nonneg (by norm_num) (mul_nonneg hδ0 hx0)
  have h2qx_le1 : 2 * ((2 * a - 1) * x_rem) ≤ 1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hz_lb h2qx_nn
  have h2 := mul_le_mul_of_nonneg_left hgap_Δ h2qx_nn
  rw [mul_sub] at h1 h2
  have h3 : 2 * ((2 * a - 1) * x_rem) * subDelta ≤ subDelta :=
    (mul_le_mul_of_nonneg_right h2qx_le1 subDelta_pos.le).trans_eq (one_mul _)
  have h4 : 2 * ((2 * a - 1) * x_rem) * t ≤ t :=
    (mul_le_mul_of_nonneg_right h2qx_le1 ht).trans_eq (one_mul _)
  have hat : (2 * a - 1) * t ≤ t := mul_le_of_le_one_left ht (by linarith)
  have h_div_eq : 2 * ((2 * a - 1) * x_rem) * (1 - 2 * m) / (9 / 2) =
      2 * ((2 * a - 1) * x_rem) * ((1 - 2 * m) / (9 / 2)) := mul_div_assoc _ _ _
  linarith

private lemma subset_plain_cap_and_supply_wide (m t tstar c_st ε L_rem : ℝ)
    (ht0 : 0 < t) (hε_t : (4 / 9) * ε ≤ t) (hL0 : 0 ≤ L_rem)
    (hm_lt : m < 1 / 2) (hm_lo : tstar - c_st - ε ≤ m)
    (hsup : (1 - 2 * (tstar - c_st)) * (2 / 9) + 2 * t ≤ L_rem) :
    max 0 ((1 - 2 * m) / (9 / 2 + 12 * subDelta) - t) ≤ L_rem ∧
      2 * m + 6 * (3 / 4 + 2 * subDelta) *
        max 0 ((1 - 2 * m) / (9 / 2 + 12 * subDelta) - t) ≤ 1 := by
  have hden_pos : 0 < 9 / 2 + 12 * subDelta := by have := subDelta_pos; linarith
  have h6κ : 6 * (3 / 4 + 2 * subDelta : ℝ) = 9 / 2 + 12 * subDelta := by ring
  constructor
  · apply max_le hL0
    have hnum_pos : 0 ≤ 1 - 2 * m := by linarith
    have hdiv_le : (1 - 2 * m) / (9 / 2 + 12 * subDelta) ≤ (1 - 2 * m) * (2 / 9) := by
      rw [div_le_iff₀ hden_pos]
      have := subDelta_pos
      nlinarith
    linarith
  · rw [h6κ]
    rcases le_total 0 ((1 - 2 * m) / (9 / 2 + 12 * subDelta) - t) with hle | hle
    · rw [max_eq_right hle, mul_sub, mul_div_cancel₀ _ hden_pos.ne']
      have hdt : 0 < (9 / 2 + 12 * subDelta) * t := mul_pos hden_pos ht0
      linarith
    · rw [max_eq_left hle, mul_zero, add_zero]
      linarith

private theorem subset_slot_fiber_count_wide
    {M : Ideal O} {H : Subgroup (O ⧸ M)ˣ} {Label Slot : Type*}
    {U a ε tstar T allowance c_no κ_no K₀ C_mom height t q_rem x_rem : ℝ} {i : ℕ}
    (F_sub : Fiber M H Label Slot U a ε tstar T allowance i)
    (hmom_sub : Moments F_sub subDelta c_no κ_no C_mom height t)
    (hamp_sub : (F_sub.rows.card : ℝ) ≤ (12 * (1 + height) * (C_mom * K₀)) *
      U ^ (HeckeInverseAmplification.sourceExponent F_sub.r - (2 * a - 1) * F_sub.r + 2 * ε + t))
    (hU : 1 < U) (hδ_lo : 2 / 5 ≤ 2 * a - 1) (hδ_hi : 2 * a - 1 ≤ 3 / 4)
    (hε0 : 0 ≤ ε) (_hε_small : ε ≤ 1 / 1000)
    (ht0 : 0 < t) (hε_t : (4 / 9) * ε ≤ t)
    (hC_mom : 0 ≤ C_mom) (hh0 : 0 ≤ height) (hf_le : 2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height)
    (hK₀ : 0 ≤ K₀)
    (hx0 : 0 ≤ x_rem) (hx1 : x_rem ≤ 1 / 2) (hqx : (2 * a - 1) * x_rem = q_rem)
    (ht_lo : 1 ≤ tstar) (ht_hi : tstar ≤ 3 / 2)
    (hcross_eq : crossing x_rem tstar = stage1Crossing (2 * a - 1) x_rem ∧
      max (shortExponent (2 * a - 1) x_rem tstar) (longExponent (2 * a - 1) tstar) =
        Budget.rowCount (2 * a - 1) x_rem)
    (S_rem' : Finset Slot) (hS_sub : S_rem' ⊆ F_sub.slots)
    (hw_pos : ∀ s ∈ S_rem', 0 < F_sub.widths s)
    (hw_mesh : ∀ s ∈ S_rem', F_sub.widths s ≤ t)
    (hL_rem : 0 < ∑ s ∈ S_rem', F_sub.widths s)
    (g_rem : Slot → ℝ)
    (hmean_g : weightedMean S_rem' F_sub.widths g_rem = q_rem)
    (hbins_sub : ∀ u ∈ F_sub.rows, ∀ s ∈ S_rem',
      HeckePrimeAmplitudeBins.amplitude (U ^ (F_sub.widths s)) ((2 * a - 1) / 2) t
        (physical M H (fun u : FreeRow => u.val) F_sub.profile F_sub.upper
          F_sub.widths F_sub.external U u s) = g_rem s)
    (hsup_inv : (1 - stage1Crossing (2 * a - 1) x_rem) / 2 + 2 * t ≤ ∑ s ∈ S_rem', F_sub.widths s)
    (hsup_plain : (1 - 2 * (tstar - stage1Crossing (2 * a - 1) x_rem)) * (2 / 9) + 2 * t ≤
      ∑ s ∈ S_rem', F_sub.widths s) :
    (F_sub.rows.card : ℝ) ≤ fiberConstant C_mom height K₀ *
      U ^ (Budget.rowCount (2 * a - 1) x_rem + (160 * ε + 4 * t + subDelta) + 6 * t + 5 * ε) := by
  have hUp : 0 < U := zero_lt_one.trans hU
  have ha12 : 1 / 2 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨hconst0, hconstP, hconstI, hconstI0⟩ := fiberConstant_bounds C_mom height K₀ hC_mom hh0 hK₀
  have hgeom := F_sub.lengths hU
  have hcross_bnd := crossing_bounds hx0 hx1 ht_lo ht_hi
  have promote (C' p q : ℝ) (hC' : C' ≤ fiberConstant C_mom height K₀)
      (hb : (F_sub.rows.card : ℝ) ≤ C' * U ^ p) (hpq : p ≤ q) :
      (F_sub.rows.card : ℝ) ≤ fiberConstant C_mom height K₀ * U ^ q :=
    hb.trans ((mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hUp.le _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU.le hpq) hconst0))
  have hI0 : (F_sub.rows.card : ℝ) ≤ fiberConstant C_mom height K₀ *
      U ^ (max 1 ((1 + 5 * F_sub.r) / 6) - (2 * a - 1) * F_sub.r + (160 * ε + 4 * t + subDelta)) :=
    promote _ _ _ hconstI0 hamp_sub (subset_no_slot_inverse_loss_wide F_sub.r a ε t hε0 ht0.le)
  have hp0 := F_sub.plain_unmarked_count hmom_sub hU ha0 hC_mom hh0 hf_le
  have hP0 : (F_sub.rows.card : ℝ) ≤ fiberConstant C_mom height K₀ *
      U ^ (1 - 2 * (2 * a - 1) * F_sub.m + (160 * ε + 4 * t + subDelta)) :=
    promote _ _ _ hconstP hp0 (subset_no_slot_plain_loss_wide F_sub.m a ε t hε0 ht0.le hgeom.2.2.1)
  have hI_br : crossing x_rem tstar ≤ F_sub.r → F_sub.r < 1 → t < (1 - F_sub.r) / 2 →
      (F_sub.rows.card : ℝ) ≤ fiberConstant C_mom height K₀ *
        U ^ (inverseExponent (2 * a - 1) x_rem F_sub.r + (160 * ε + 4 * t + subDelta)) := by
    intro hrc hr1 hvt
    obtain ⟨hz0, _, hcap1, hcap2⟩ :=
      HeckeDetectorBranchBudget.inverse_requested_capacity F_sub.r t
        (hcross_bnd.1.trans hrc) hr1 ht0 hvt
    have hz_sup : (1 - F_sub.r) / 2 - t ≤ ∑ s ∈ S_rem', F_sub.widths s := by
      have hcr : stage1Crossing (2 * a - 1) x_rem ≤ F_sub.r := hcross_eq.1 ▸ hrc
      linarith
    have hb := HeckeDetectorInverseFiberCount.inverse_fiber_count M H
      F_sub.rows F_sub.nonempty F_sub.family U a ε tstar T allowance i hU ha12
      (fun u => (F_sub.witness u).toWitness) F_sub.label F_sub.left F_sub.right
      F_sub.fixed_label F_sub.fixed_left F_sub.fixed_right S_rem' (fun u => u.val)
      F_sub.profile F_sub.upper F_sub.widths g_rem F_sub.external
      t t ((1 - F_sub.r) / 2 - t) t C_mom height
      ht0.le ht0 hw_pos hw_mesh hL_rem hz0 hz_sup hbins_sub
      hC_mom hh0 hf_le hcap1 hcap2
      (fun selected hsel hc1 hc2 n hn σ hσ freq hfreq' =>
        hmom_sub.inverse_marked selected (hsel.trans hS_sub) hc1 hc2 n hn σ hσ freq hfreq')
    rw [hmean_g] at hb
    exact promote _ _ _ hconstI hb
      (subset_inverse_marked_loss_wide F_sub.r a x_rem q_rem ε t hqx (by linarith) hδ_hi hx0 hx1 hε0 ht0.le)
  have hP_br : F_sub.r ≤ crossing x_rem tstar → F_sub.m < 1 / 2 →
      t < (1 - 2 * F_sub.m) / (9 / 2) →
      (F_sub.rows.card : ℝ) ≤ fiberConstant C_mom height K₀ *
        U ^ (1 - 2 * (2 * a - 1) * F_sub.m -
          2 * ((2 * a - 1) * x_rem) * (1 - 2 * F_sub.m) / (9 / 2) +
          (160 * ε + 4 * t + subDelta)) := by
    intro hrc hm_lt _
    let z_req : ℝ := max 0 ((1 - 2 * F_sub.m) / (9 / 2 + 12 * subDelta) - t)
    have hm_lo : tstar - stage1Crossing (2 * a - 1) x_rem - ε ≤ F_sub.m := by
      have hcr : F_sub.r ≤ stage1Crossing (2 * a - 1) x_rem := hcross_eq.1 ▸ hrc
      exact (sub_le_sub_right (sub_le_sub_left hcr tstar) ε).trans hgeom.1
    obtain ⟨hz_sup, hcap_pl⟩ := subset_plain_cap_and_supply_wide F_sub.m t tstar
      (stage1Crossing (2 * a - 1) x_rem) ε (∑ s ∈ S_rem', F_sub.widths s)
      ht0 hε_t hL_rem.le hm_lt hm_lo hsup_plain
    have hb := HeckeDetectorPlainFiberCount.plain_fiber_count M H
      F_sub.rows F_sub.nonempty F_sub.family U a ε tstar T allowance i hU ha12
      (fun u => (F_sub.witness u).toWitness) F_sub.label F_sub.left F_sub.right
      F_sub.fixed_label F_sub.fixed_left F_sub.fixed_right S_rem' (fun u => u.val)
      F_sub.profile F_sub.upper F_sub.widths g_rem F_sub.external
      t t z_req (3 / 4 + 2 * subDelta) t C_mom height
      ht0.le ht0 hw_pos hw_mesh hL_rem (le_max_left _ _) hz_sup hbins_sub
      (by have := subDelta_pos; positivity)
      hC_mom hh0 hf_le hcap_pl
      (fun selected hsel hcap' j k hjk σ hσ freq hfreq' =>
        hmom_sub.plain_marked selected (hsel.trans hS_sub) hcap' j k hjk σ hσ freq hfreq')
    rw [hmean_g] at hb
    exact promote _ _ _ hconstP hb
      (subset_plain_marked_loss_wide F_sub.m a x_rem q_rem z_req ε t hqx (by linarith) hδ_hi
        hx0 hx1 hgeom.2.2.2.2 hm_lt (le_max_right _ _) hε0 ht0.le)
  have hc_br := count_bound_of_crossing_branches (F_sub.rows.card : ℝ)
    (fiberConstant C_mom height K₀) U (2 * a - 1) x_rem tstar F_sub.r F_sub.m
    (160 * ε + 4 * t + subDelta) t ε hconst0 hU.le (by linarith) (by linarith) hx0 hx1
    ht_lo ht_hi ht0.le hε0 hgeom.1 hgeom.2.1 hI0 hP0 hI_br hP_br
  rwa [hcross_eq.2] at hc_br

/-- Unconditional four-field moment supply on `F : SourceData D` with height exponent `τ`
additionally capped by `2 * τ ≤ τ_cap` (`0 < τ_cap`) via `D.height_choice ((Jtot : ℝ) + D.t / τ_cap)`. -/
theorem sub_moments_uncalibrated_capped
    (hβ51 : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta)
    (D : HighData subDelta)
    (hfine : ∀ j, D.ell j ≤ detectorMesh subDelta D.t / 200)
    (F : SourceData D) {c_raw κ_raw τ_cap : ℝ}
    (hc_raw : 0 < c_raw) (hκ_raw : 0 < κ_raw) (hτ_cap : 0 < τ_cap) :
    ∃ τ : ℝ, 0 < τ ∧ τ < (1 / 200 : ℝ) / 2 ∧ 4 * τ < (1 / 200) * D.cost ∧ τ < D.t ∧
      2 * τ ≤ D.t ∧ 2 * τ ≤ τ_cap ∧ τ * (2 + 4 * D.eps) < D.t ∧
      ∀ η : Character, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
        1 < Z ∧ ∀ rows : Finset FreeRow, (∀ u ∈ rows, Z ^ (1 / 100 : ℝ) ≤ rowNorm u) →
        ∀ d : ℝ, (1 / 200 : ℝ) ≤ d →
        ∀ (a tstar T allowance : ℝ) (i : ℕ)
          (B : Batch F.modulus ⊤ (Sum Bool (RayQuotient.Characters F.modulus ⊤)) (Fin D.N)
            (Z ^ d) a D.ε tstar T allowance i),
          B.rows ⊆ rows →
          B.data = sourceMomentData F.modulus ⊤ le_top F.S F.exclusions.prime η →
          B.profile = (fun _ x => (F.w x : ℂ)) →
          B.widths = (fun s => D.ell s / d) →
          B.upper = (fun _ => 2) →
          (∀ s, (B.external s).re = 17 / 50) →
          (∀ s, |(B.external s).im| ≤ Z ^ (2 * τ)) →
          ∀ bin label left right, ∀ hne : (B.fiberRows bin label left right).Nonempty,
            Moments (B.fiber bin label left right hne) subDelta
              c_raw κ_raw (C * Z ^ D.t) (Z ^ (2 * τ)) D.t := by
  let Label := Sum Bool (RayQuotient.Characters F.modulus ⊤)
  letI : Fintype Label := Fintype.ofFinite _
  have hcert : ∀ bΦ : ℝ, 0 < bΦ →
      CenteredMomentEnergyCappedWidthInduction.CertifiedBand (α := Fin D.N) F.modulus ⊤ le_top
        (fun x => conj (F.W x)) 2 (1 / 4) (9 / 4) bΦ 0 1 (33 / 50) (33 / 50) 2
        (CenteredMomentDetectorPlainMomentParameters.kappaPlain D)
        (CenteredMomentDetectorPlainMomentParameters.stageError D)
        (CenteredMomentEnergyWidthSchedule.count 2
          (CenteredMomentDetectorPlainMomentParameters.stageError D)) := by
    intro bΦ hbΦ
    have hp := CenteredMomentDetectorPlainMomentParameters.fixed_parameters D
    have hβ_hi : HeckeZeroSupremum.beta ≤ 7 / 8 :=
      HeckeCommonProbe.beta_le_seven_eighths ProbeFinalAssemblyUnconditional.common_probe
    have hsubD : subDelta = 1 / 100000000 := rfl
    exact CenteredMomentEnergyCertifiedExistence.terminal_certificate (α := Fin D.N)
      F.modulus ⊤ le_top (fun x => conj (F.W x)) 1 2 (1 / 4) (9 / 4) bΦ 0 1
      (33 / 50) (33 / 50) 2
      (CenteredMomentDetectorPlainMomentParameters.kappaPlain D)
      (CenteredMomentDetectorPlainMomentParameters.stageError D)
      (by norm_num) (CenteredMomentDetectorPlainSlotProfile.conjugate_source_support F)
      (Complex.conjCLE.contDiff.comp (F.W.smooth (⊤ : ℕ∞)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbΦ (by norm_num) (by norm_num)
      hp.2.2.2.2.1.le hp.2.2.1 hβ51
      (by unfold CenteredMomentDetectorPlainMomentParameters.kappaPlain; linarith)
  obtain ⟨hp, hz⟩ := plain_inputs F hcert
  let mesh := detectorMesh subDelta D.t
  have hmesh : 0 < mesh := detectorMesh_pos subDelta_pos D.t_pos
  obtain ⟨Jr, hraw_prof⟩ := ProbeDetectorInverseRawField.fixed_raw_profiles c_raw κ_raw hc_raw hκ_raw
  obtain ⟨Jim, him⟩ := ProbeDetectorInverseMarkedField.source_batch_inverse_marked F.modulus ⊤ le_top F
  obtain ⟨Jm, hm⟩ := ProbeDetectorPlainMarkedFineField.source_batch_plain_marked_fine F mesh hmesh hfine hp
  obtain ⟨Ju, hu⟩ := ProbeDetectorPlainUnmarkedRestrictedField.source_batch_plain_unmarked D F hz
  let Jtot : ℕ := Jr + Jim + Jm + Ju
  let J_cap : ℝ := (Jtot : ℝ) + D.t / τ_cap
  have hJ_cap : 0 ≤ J_cap := add_nonneg (Nat.cast_nonneg Jtot) (div_nonneg D.t_pos.le hτ_cap.le)
  obtain ⟨τ, hτ, hτd, hτcost, hτt, hτJ, hτeps⟩ := D.height_choice J_cap hJ_cap
  have hτJ_tot : 2 * τ * (1 + (Jtot : ℝ)) ≤ D.t := by
    have hle : 1 + (Jtot : ℝ) ≤ 1 + J_cap := by
      dsimp only [J_cap]; linarith [div_nonneg D.t_pos.le hτ_cap.le]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hτJ
  have hτ2 : 2 * τ ≤ D.t := by
    have h0 : 0 ≤ (Jtot : ℝ) := Nat.cast_nonneg Jtot
    nlinarith only [hτJ_tot, h0, hτ]
  have hτ_le_cap : 2 * τ ≤ τ_cap := by
    have h1 : 2 * τ * (D.t / τ_cap) ≤ D.t := by
      have hle : D.t / τ_cap ≤ 1 + J_cap := by
        dsimp only [J_cap]; linarith [Nat.cast_nonneg (α := ℝ) Jtot]
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hτJ
    have h2 : (2 * τ / τ_cap) * D.t ≤ 1 * D.t := by
      calc (2 * τ / τ_cap) * D.t = 2 * τ * (D.t / τ_cap) := by ring
        _ ≤ D.t := h1
        _ = 1 * D.t := (one_mul _).symm
    exact (div_le_one hτ_cap).mp (le_of_mul_le_mul_right h2 D.t_pos)
  refine ⟨τ, hτ, hτd, hτcost, hτt, hτ2, hτ_le_cap, hτeps, ?_⟩
  intro η
  let data_η := sourceMomentData F.modulus ⊤ le_top F.S F.exclusions.prime η
  choose Cr_l hCr_l hb_raw using (fun label : Label => hraw_prof (data_η label))
  let Cr : ℝ := 1 + ∑ label : Label, Cr_l label
  have hCr : 0 < Cr := by
    have h0 := Finset.sum_nonneg (fun label (_ : label ∈ Finset.univ) => (hCr_l label).le)
    dsimp [Cr]; linarith
  have hCr_le (label : Label) : Cr_l label ≤ Cr := by
    have he := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hCr_l j).le) (Finset.mem_univ label)
    dsimp [Cr]; linarith
  obtain ⟨Cim, hCim, him⟩ := him η
  obtain ⟨Cm, hCm, hm⟩ := hm η
  obtain ⟨Cu, hCu, hu⟩ := hu η
  let Ctot : ℝ := (Cr + Cim + Cm + Cu) * (2 : ℝ) ^ Jtot
  refine ⟨Ctot, by dsimp [Ctot]; positivity, ?_⟩
  filter_upwards [him, hm, hu] with Z him hm hu
  have hZ1 : 1 < Z := him.1
  have hZp : 0 < Z := zero_lt_one.trans hZ1
  refine ⟨hZ1, ?_⟩
  intro rows hrows d hd a tstar T allowance i B hB hdata hprofile hwidth hupper hextre hextim
    bin label left right hne
  let height : ℝ := Z ^ (2 * τ)
  have hh0 : 0 ≤ height := Real.rpow_nonneg hZp.le _
  have hh1 : 1 ≤ height := Real.one_le_rpow hZ1.le (by positivity)
  have h1h : 1 + height ≤ 2 * height := by linarith
  have hpow_le (K : ℕ) (hK : K ≤ Jtot) :
      (1 + height) ^ K ≤ (2 : ℝ) ^ Jtot * Z ^ D.t := by
    calc (1 + height) ^ K
        ≤ (1 + height) ^ Jtot := pow_le_pow_right₀ (by linarith) hK
      _ ≤ (2 * height) ^ Jtot := pow_le_pow_left₀ (by positivity) h1h Jtot
      _ = (2 : ℝ) ^ Jtot * (Z ^ (2 * τ)) ^ Jtot := by rw [mul_pow]
      _ = (2 : ℝ) ^ Jtot * Z ^ (2 * τ * (Jtot : ℝ)) := by
          rw [← Real.rpow_natCast (Z ^ (2 * τ)) Jtot, ← Real.rpow_mul hZp.le]
      _ ≤ (2 : ℝ) ^ Jtot * Z ^ D.t :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hZ1.le (by nlinarith [hτ.le, hτJ_tot]))
            (by positivity)
  have hCr' (l : Label) : Cr_l l * (1 + height) ^ Jr ≤ Ctot * Z ^ D.t := by
    calc Cr_l l * (1 + height) ^ Jr
        ≤ (Cr + Cim + Cm + Cu) * ((2 : ℝ) ^ Jtot * Z ^ D.t) :=
          mul_le_mul (by linarith [hCr_le l]) (hpow_le Jr (by dsimp [Jtot]; omega))
            (by positivity) (by positivity)
      _ = Ctot * Z ^ D.t := by dsimp [Ctot]; ring
  have hCim' : Cim * (1 + height) ^ Jim ≤ Ctot * Z ^ D.t := by
    calc Cim * (1 + height) ^ Jim
        ≤ (Cr + Cim + Cm + Cu) * ((2 : ℝ) ^ Jtot * Z ^ D.t) :=
          mul_le_mul (by linarith) (hpow_le Jim (by dsimp [Jtot]; omega)) (by positivity) (by positivity)
      _ = Ctot * Z ^ D.t := by dsimp [Ctot]; ring
  have hCm' : Cm * (1 + height) ^ Jm ≤ Ctot * Z ^ D.t := by
    calc Cm * (1 + height) ^ Jm
        ≤ (Cr + Cim + Cm + Cu) * ((2 : ℝ) ^ Jtot * Z ^ D.t) :=
          mul_le_mul (by linarith) (hpow_le Jm (by dsimp [Jtot]; omega)) (by positivity) (by positivity)
      _ = Ctot * Z ^ D.t := by dsimp [Ctot]; ring
  have hCu' : Cu * (1 + height) ^ Ju ≤ Ctot * Z ^ D.t := by
    calc Cu * (1 + height) ^ Ju
        ≤ (Cr + Cim + Cm + Cu) * ((2 : ℝ) ^ Jtot * Z ^ D.t) :=
          mul_le_mul (by linarith) (hpow_le Ju (by dsimp [Jtot]; omega)) (by positivity) (by positivity)
      _ = Ctot * Z ^ D.t := by dsimp [Ctot]; ring
  let F_fib := B.fiber bin label left right hne
  have hUp : 0 < Z ^ d := Real.rpow_pos_of_pos hZp _
  have hU0 : 0 ≤ Z ^ d := hUp.le
  have hfd : F_fib.rowData = data_η label := by
    change B.data label = data_η label; rw [hdata]
  have him_val := him.2 d hd a D.ε tstar T allowance i B hdata hprofile hupper hwidth hextre
    bin label left right hne height hh0
  have hmarked := hm.2 rows hrows d hd a tstar T allowance i B hB hdata hprofile hwidth
    (fun s => by rw [hupper]) hextre bin label left right hne height hh0 hextim
  have hunmarked := hu.2 rows hrows d hd a tstar T allowance i B hB hdata hprofile hwidth
    bin label left right hne height hh0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn σ hσ t ht
    have hpair := hb_raw label F_fib.reverse n hn (Z ^ d) hUp tstar F_fib.r σ hσ height t hh0 ht
    rw [hfd]
    exact ⟨ProbeFinalAssembly.rawMoment_mono_constant hpair.1 (hCr' label),
      ProbeFinalAssembly.rawMoment_mono_constant hpair.2 (hCr' label)⟩
  · intro selected hselected hfirst hsecond n hn σ hσ t ht
    exact (him_val selected hselected hfirst hsecond n hn σ hσ t ht).trans
      (mul_le_mul_of_nonneg_right hCim' (Real.rpow_nonneg hU0 _))
  · intro selected hselected hcap j k hjk σ hσ t ht
    exact (hmarked selected hselected hcap j k hjk σ hσ t ht).trans
      (mul_le_mul_of_nonneg_right hCm' (Real.rpow_nonneg hU0 _))
  · intro j k hjk σ hσ t ht
    exact (hunmarked j k hjk σ hσ t ht).1.trans
      (mul_le_mul_of_nonneg_right hCu' (Real.rpow_nonneg hU0 _))

/-- Subset-slot uncalibrated row-count bound on `S_rem'` across `2/5 ≤ 2*a - 1 ≤ 3/4` and
`1/100 ≤ d ≤ 4/5`, with `2 * τ ≤ τ_cap`. -/
theorem uncalibrated_subset_slot_row_count_wide
    (hβ51 : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta)
    (D_dual : HighData subDelta)
    (hfine : ∀ j, D_dual.ell j ≤ detectorMesh subDelta D_dual.t / 200)
    (F_dual : SourceData D_dual) {τ_cap : ℝ} (hτ_cap : 0 < τ_cap) (n_bins : ℕ) :
    ∃ (τ : ℝ) (K_cnt : ℝ), 0 < τ ∧ 2 * τ ≤ D_dual.t ∧ 2 * τ ≤ τ_cap ∧ 0 < K_cnt ∧
      ∀ η : Character, ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ Z : ℝ in atTop,
        1 < Z ∧
        ∀ d : ℝ, 1 / 100 ≤ d → d ≤ 4 / 5 →
        ∀ (a : ℝ) (i : ℕ), i ≤ n_bins → 2 / 5 ≤ 2 * a - 1 → 2 * a - 1 ≤ 3 / 4 →
        ∀ S_rem' : Finset (Fin D_dual.N), S_rem'.Nonempty →
        ∀ zs : Fin D_dual.N → ℂ, (∀ s, (zs s).re = 17 / 50) → (∀ s, |(zs s).im| ≤ Z ^ (2 * τ)) →
        ∀ bin_rem : BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t,
        let U_d := Z ^ d
        let widths_d : Fin D_dual.N → ℝ := fun s => D_dual.ell s / d
        let q_rem := weightedMean S_rem' widths_d (binValue S_rem' ((2 * a - 1) / 2) D_dual.t bin_rem)
        let δ := 2 * a - 1
        let x_rem := q_rem / δ
        let tstar := Endpoint.balancedCutoff δ (1 / 2 - x_rem)
        (1 - stage1Crossing δ x_rem) / 2 + 2 * D_dual.t ≤ ∑ s ∈ S_rem', widths_d s →
        (1 - 2 * (tstar - stage1Crossing δ x_rem)) * (2 / 9) + 2 * D_dual.t ≤
          ∑ s ∈ S_rem', widths_d s →
        ∀ rows_bin : Finset FreeRow,
          (∀ u ∈ rows_bin, Z ^ (1 / 100 : ℝ) ≤ rowNorm u ∧ rowNorm u ≤ Z ^ (d - D_dual.t)) →
          (∀ u ∈ rows_bin, detectorMaximum
            (sourceDetectorFamily F_dual.S F_dual.exclusions.prime η u
              (rayCubeFamily F_dual.modulus ⊤ le_top u))
            (3 * (i + 1 : ℕ) * Z ^ τ) < a + 2 * D_dual.e) →
          (∀ u ∈ rows_bin, a ≤ detectorMaximum
            (sourceDetectorFamily F_dual.S F_dual.exclusions.prime η u
              (rayCubeFamily F_dual.modulus ⊤ le_top u))
            ((3 * i : ℕ) * Z ^ τ)) →
          (∀ u ∈ rows_bin, ∀ s ∈ S_rem',
            HeckePrimeAmplitudeBins.amplitude (U_d ^ (widths_d s)) ((2 * a - 1) / 2) D_dual.t
              (physical F_dual.modulus ⊤ (fun u : FreeRow => u.val)
                (fun _ x => (F_dual.w x : ℂ)) (fun _ => 2) widths_d zs U_d u s) =
              binValue S_rem' ((2 * a - 1) / 2) D_dual.t bin_rem s) →
          (rows_bin.card : ℝ) ≤ K_cnt * C0 *
            Z ^ (d * Budget.rowCount δ x_rem + 200 * D_dual.ε + 20 * D_dual.t + subDelta) := by
  let Label := Sum Bool (RayQuotient.Characters F_dual.modulus ⊤)
  letI : Fintype Label := Fintype.ofFinite _
  obtain ⟨c_no, κ_no, K₀, hc_no, _, hκ_no, hK₀, hamp⟩ :=
    HeckeDetectorNoSlotInverseCount.no_slot_inverse_count
      F_dual.modulus ⊤ le_top F_dual.S F_dual.w F_dual.smooth F_dual.compact
      F_dual.positive_support (fun y => (F_dual.bounded y).1) F_dual.nonzero
      1 2 1 (by norm_num) (by norm_num) (by norm_num) F_dual.support
      (fun y => (F_dual.bounded y).2) 2 D_dual.t (by norm_num) D_dual.t_pos
  obtain ⟨τ, hτ, _hτd, _hτcost, _, hτ2, hτ_le_cap, _, hmom_all⟩ :=
    sub_moments_uncalibrated_capped hβ51 D_dual hfine F_dual hc_no hκ_no hτ_cap
  obtain ⟨K_pref, hK_pref, hpref⟩ :=
    source_count_prefactor_eventually (Label := Label) D_dual.N (1 / 100) (4 / 5)
      D_dual.t (2 * τ) D_dual.t D_dual.t K₀ (by norm_num) (by norm_num)
      D_dual.t_pos (by positivity) D_dual.t_pos
  refine ⟨τ, K_pref, hτ, hτ2, hτ_le_cap, hK_pref, ?_⟩
  intro η
  obtain ⟨C0, hC0, hmom_η⟩ := hmom_all η
  have hbatches := actual_source_batch_uncalibrated F_dual.modulus ⊤ le_top
    F_dual.S F_dual.exclusions η
    (1 / 100) (4 / 5) τ D_dual.ε D_dual.e D_dual.κ D_dual.cost D_dual.t (1 / 2) D_dual.t n_bins
    (by norm_num) (by norm_num) (by norm_num) hτ
    (by linarith) (by linarith) D_dual.epsilon_pos D_dual.e_pos D_dual.e_small
    D_dual.kappa_pos D_dual.kappa_small D_dual.cost_pos.le D_dual.t_pos (by norm_num) D_dual.t_pos
    (by nlinarith [D_dual.detector_budget])
  refine ⟨C0, hC0, ?_⟩
  filter_upwards [hmom_η, hbatches, hpref,
    eventually_all_rpow_ge hamp (1 / 100) (by norm_num),
    source_count_frequency_eventually n_bins (4 / 5) τ (2 * τ) (by norm_num) hτ (by linarith),
    eventually_all_rpow_ge (eventually_gt_atTop (1 : ℝ)) (1 / 100) (by norm_num)]
    with Z hmomZ hbatch hpref hampZ hfreq hU1
  have hZ1 : 1 < Z := hmomZ.1
  have hZp : 0 < Z := zero_lt_one.trans hZ1
  refine ⟨hZ1, ?_⟩
  intro d hd hd' a i hi hδ_lo hδ_hi S_rem' hS_ne zs hzre hzim bin_rem
    U_d widths_d q_rem δ x_rem tstar hsup_inv hsup_plain rows_bin hrows hnext hcurrent hbins_rem
  by_cases hrows_ne : rows_bin.Nonempty
  · have ha_lo : 51 / 100 < a := by linarith
    have ha_hi : a ≤ 1 := by linarith
    have hδ_pos : 0 < δ := by linarith
    have hδ_56 : δ ≤ 5 / 6 := by linarith
    have hd_pos : 0 < d := by linarith
    have hU_gt1 : 1 < U_d := hU1 d hd
    have hU_pos : 0 < U_d := zero_lt_one.trans hU_gt1
    have hw_pos (s : Fin D_dual.N) : 0 < widths_d s :=
      div_pos (D_dual.slots_bounds s).1 hd_pos
    have hw_mesh (s : Fin D_dual.N) : widths_d s ≤ D_dual.t := by
      dsimp [widths_d]
      rw [div_le_iff₀ hd_pos]
      have h1 := (D_dual.slots_bounds s).2.2
      have h2 := D_dual.t_pos
      nlinarith
    have hL_rem : 0 < ∑ s ∈ S_rem', widths_d s :=
      Finset.sum_pos (fun s _ => hw_pos s) hS_ne
    have ⟨u_wit, hu_wit⟩ := hrows_ne
    have hq_bounds : 0 ≤ q_rem ∧ q_rem ≤ δ / 2 := by
      dsimp [q_rem, δ]
      apply weightedMean_bounds S_rem' widths_d _ (2 * a - 1)
        (fun s _ => (hw_pos s).le) hL_rem
      intro s hs
      rw [← hbins_rem u_wit hu_wit s hs]
      exact HeckePrimeAmplitudeBins.amplitude_bounds _ _ _ _ (by linarith)
    have hx0 : 0 ≤ x_rem := div_nonneg hq_bounds.1 hδ_pos.le
    have hx1 : x_rem ≤ 1 / 2 := (div_le_iff₀ hδ_pos).mpr (by linarith [hq_bounds.2])
    have hqx : δ * x_rem = q_rem := by dsimp [x_rem]; field_simp [hδ_pos.ne']
    have ht_bounds : 1 ≤ tstar ∧ tstar ≤ 3 / 2 := by
      have hc := HeckeDetectorAdaptiveCutoff.cutoff_bounds δ q_rem hδ_pos.le
      rwa [HeckeDetectorAdaptiveCutoff.cutoff_eq_balanced δ q_rem hδ_pos hδ_56
        hq_bounds.1 hq_bounds.2] at hc
    have hcross_eq := stage1_crossing_and_count_eq hδ_pos.le hδ_56 hx0 hx1
    have hell_pos (k : Fin D_dual.N) : 0 < D_dual.ell k := (D_dual.slots_bounds k).1
    have hell_hi (k : Fin D_dual.N) : D_dual.ell k ≤ (1 / 100 : ℝ) * (1 / 2) := by
      have h1 := (D_dual.slots_bounds k).2.2
      have h2 := D_dual.t_small
      linarith
    let WC : Fin D_dual.N → ℝ → ℂ := fun _ x => (F_dual.w x : ℂ)
    obtain ⟨B, hBr, hBd, _hRev, hSlots, hWidths, hW, hUpper, hExt, _hMesh, hBin, _hFam⟩ :=
      hbatch d hd hd' rows_bin hrows_ne (fun u hu => (hrows u hu).1)
        (fun u hu => (hrows u hu).2) a i hi ha_lo ha_hi hnext hcurrent
        tstar ht_bounds.1 ht_bounds.2 D_dual.N D_dual.ell hell_pos hell_hi D_dual.slots_sum
        WC (fun _ => 2) zs
    let C_mom := C0 * Z ^ D_dual.t
    let height := Z ^ (2 * τ)
    have hC_mom : 0 ≤ C_mom := mul_nonneg hC0.le (Real.rpow_nonneg hZp.le _)
    have hh0 : 0 ≤ height := Real.rpow_nonneg hZp.le _
    have hf_le : 2 * Real.pi * ((Z ^ d) ^ (τ / (2 * (4 / 5 : ℝ)))) + (3 * i : ℕ) * Z ^ τ ≤ height :=
      hfreq d hd' i hi
    obtain ⟨hconst0, _, _, _⟩ := fiberConstant_bounds C_mom height K₀ hC_mom hh0 hK₀
    let exp_fib : ℝ := Budget.rowCount δ x_rem + (160 * D_dual.ε + 4 * D_dual.t + subDelta) +
      6 * D_dual.t + 5 * D_dual.ε
    have hε_t : (4 / 9) * D_dual.ε ≤ D_dual.t := by
      have hr_le : D_dual.rmin ≤ 1 := by
        have hb0 := (D_dual.slots_bounds ⟨0, D_dual.slots_pos⟩).2
        linarith [D_dual.t_small]
      nlinarith [D_dual.epsilon_gap, D_dual.epsilon_pos, D_dual.t_pos]
    have hsub_fiber : ∀ bin_f label J K, ∀ hne : (B.fiberRows bin_f label J K).Nonempty,
        ((B.fiber bin_f label J K hne).rows.card : ℝ) ≤
          fiberConstant C_mom height K₀ * U_d ^ exp_fib := by
      intro bin_f label J K hne
      have hmom_sub := hmomZ.2 rows_bin (fun u hu => (hrows u hu).1) d (by linarith)
        a tstar (Z ^ τ) ((Z ^ d) ^ (τ / (2 * (4 / 5 : ℝ)))) i B
        (by rw [hBr]) hBd hW hWidths hUpper (by rw [hExt]; exact hzre)
        (by rw [hExt]; exact hzim) bin_f label J K hne
      have hgeom := (B.fiber bin_f label J K hne).lengths hU_gt1
      have hr0 : 0 ≤ (B.fiber bin_f label J K hne).r := by
        linarith [hgeom.2.2.2.1, ht_bounds.1, D_dual.epsilon_small]
      have hr2 : (B.fiber bin_f label J K hne).r ≤ 2 := by
        linarith [hgeom.2.1, ht_bounds.2, D_dual.epsilon_small]
      have hsub_rows : (B.fiber bin_f label J K hne).rows ⊆ rows_bin := by
        intro u hu
        have huB : u ∈ B.rows := batch_fiber_rows_subset_wide B bin_f label J K hne hu
        rwa [hBr] at huB
      have hi0 := hampZ d hd (B.fiber bin_f label J K hne).rows
        (B.fiber bin_f label J K hne).family a D_dual.ε tstar (Z ^ τ)
        ((Z ^ d) ^ (τ / (2 * (4 / 5 : ℝ)))) i hU_gt1 (by linarith)
        (fun u => ((B.fiber bin_f label J K hne).witness u).toWitness)
        (B.fiber bin_f label J K hne).label (B.fiber bin_f label J K hne).left
        (B.fiber bin_f label J K hne).right
        (B.fiber bin_f label J K hne).fixed_label (B.fiber bin_f label J K hne).fixed_left
        (B.fiber bin_f label J K hne).fixed_right hr0 hr2
        (B.fiber bin_f label J K hne).rowData (B.fiber bin_f label J K hne).reverse
        C_mom height hC_mom hh0 hf_le
        (B.fiber bin_f label J K hne).row_norm (B.fiber bin_f label J K hne).row_coeff
        hmom_sub.inverse_raw
      have hS_sub : S_rem' ⊆ (B.fiber bin_f label J K hne).slots := by
        change S_rem' ⊆ B.slots; rw [hSlots]; exact Finset.subset_univ _
      have hw_eq : (B.fiber bin_f label J K hne).widths = widths_d := hWidths
      have hp_eq : (B.fiber bin_f label J K hne).profile = WC := hW
      have hu_eq : (B.fiber bin_f label J K hne).upper = (fun _ => 2) := hUpper
      have he_eq : (B.fiber bin_f label J K hne).external = zs := hExt
      exact subset_slot_fiber_count_wide (B.fiber bin_f label J K hne) hmom_sub hi0
        hU_gt1 hδ_lo hδ_hi D_dual.epsilon_pos.le D_dual.epsilon_small
        D_dual.t_pos hε_t hC_mom hh0 hf_le hK₀ hx0 hx1 hqx ht_bounds.1 ht_bounds.2 hcross_eq
        S_rem' hS_sub (fun s _ => by rw [hw_eq]; exact hw_pos s)
        (fun s _ => by rw [hw_eq]; exact hw_mesh s) (by rw [hw_eq]; exact hL_rem)
        (binValue S_rem' ((2 * a - 1) / 2) D_dual.t bin_rem)
        (by rw [hw_eq])
        (fun u hu s hs => by
          rw [hp_eq, hu_eq, hw_eq, he_eq]
          exact hbins_rem u (hsub_rows hu) s hs)
        (by rw [hw_eq]; exact hsup_inv)
        (by rw [hw_eq]; exact hsup_plain)
    have hB_card := batch_const_card_bound_wide (Label := Label) B
      (fiberConstant C_mom height K₀) exp_fib hconst0 hU_pos hsub_fiber
    have hpref_val := hpref d hd hd' C0 a D_dual.ε tstar (Z ^ τ)
      ((Z ^ d) ^ (τ / (2 * (4 / 5 : ℝ)))) i hC0.le ha_hi B
      (by rw [hSlots]; simp) hBin
    have hcard_le : (rows_bin.card : ℝ) ≤
        (K_pref * C0 * Z ^ (D_dual.t + 2 * τ + D_dual.t)) * U_d ^ exp_fib := by
      rw [← hBr]
      exact hB_card.trans (mul_le_mul_of_nonneg_right hpref_val (Real.rpow_nonneg hU_pos.le _))
    calc (rows_bin.card : ℝ)
        ≤ (K_pref * C0 * Z ^ (D_dual.t + 2 * τ + D_dual.t)) * U_d ^ exp_fib := hcard_le
      _ = K_pref * C0 * (Z ^ (D_dual.t + 2 * τ + D_dual.t) * Z ^ (d * exp_fib)) := by
          dsimp [U_d]; rw [← Real.rpow_mul hZp.le]; ring
      _ = K_pref * C0 * Z ^ ((D_dual.t + 2 * τ + D_dual.t) + d * exp_fib) := by
          rw [← Real.rpow_add hZp]
      _ ≤ K_pref * C0 * Z ^ (d * Budget.rowCount δ x_rem + 200 * D_dual.ε + 20 * D_dual.t + subDelta) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK_pref.le hC0.le)
          apply Real.rpow_le_rpow_of_exponent_le hZ1.le
          dsimp [exp_fib]
          have herr_nn : 0 ≤ 165 * D_dual.ε + 10 * D_dual.t + subDelta := by
            have := D_dual.epsilon_pos; have := D_dual.t_pos; have := subDelta_pos; positivity
          have hd_err : d * (165 * D_dual.ε + 10 * D_dual.t + subDelta) ≤
              (4 / 5) * (165 * D_dual.ε + 10 * D_dual.t + subDelta) :=
            mul_le_mul_of_nonneg_right hd' herr_nn
          linarith [hτ2, D_dual.epsilon_pos, D_dual.t_pos, subDelta_pos]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hrows_ne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Part II: Wide-`d_outer` (`8/25 ≤ d_outer ≤ 5/6`) ray-prime, disjointness, and Case-3 polynomial bounds -/

/-- Pointwise `canonicalPrimeAmplitude` bound `(U ^ (D.ell j / d_outer)) ^ ((2*a - 1)/2 + D_dual.t)`
uniformly across `8/25 ≤ d_outer ≤ 5/6` and `5/100 ≤ H_free ≤ 1` (`d_ray = (2/3) d_outer H_free + D_dual.t ≥ 1/100`). -/
theorem dual_ray_prime_bin_supply_wide
    {Δ Δ_dual : ℝ} (D : Parameters.HighData Δ) (D_dual : Parameters.HighData Δ_dual)
    (emb : Fin D.N ↪ Fin D_dual.N)
    (hemb : ∀ j, D_dual.ell (emb j) = (2 / 3 : ℝ) * D.ell j)
    (F_dual : ProbeFinalAssembly.SourceData D_dual)
    {τ_dual : ℝ} (hτ_pos : 0 < τ_dual) (_hτ_le : 2 * τ_dual ≤ D_dual.t)
    (n_bins : ℕ) :
    ∀ data : RowData, ∃ U_ray : ℝ, 1 < U_ray ∧
      ∀ U : ℝ, U_ray ≤ U →
      ∀ {d_outer H_free : ℝ}, 8 / 25 ≤ d_outer → d_outer ≤ 5 / 6 →
        5 / 100 ≤ H_free → H_free ≤ 1 →
      let Z_dual := U ^ (3 / (2 * d_outer))
      ∀ {i_bin : ℕ} {a : ℝ}, 1 ≤ i_bin → i_bin ≤ n_bins → 51 / 100 ≤ a → a ≤ 1 →
      ∀ u : FreeRow, Z_dual ^ (1 / 100 : ℝ) ≤ rowNorm u → rowNorm u ≤ U ^ H_free →
        detectorMaximum (sourceDetectorFamily F_dual.S F_dual.exclusions.prime
          (deletedBase data).inverse u (rayCubeFamily F_dual.modulus ⊤ le_top u))
          (3 * (i_bin + 1 : ℕ) * Z_dual ^ τ_dual) < a + 2 * D_dual.e →
      ∀ ζ : ℂ, ζ.re = 17 / 50 → |ζ.im| ≤ Z_dual ^ τ_dual →
      ∀ j : Fin D.N,
        ‖HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
          F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ≤
        (U ^ (D.ell j / d_outer)) ^ ((2 * a - 1) / 2 + D_dual.t) := by
  letI : Fintype (RayQuotient.Characters F_dual.modulus ⊤) := Fintype.ofFinite _
  obtain ⟨C_ray, _hC_ray, hray⟩ :=
    HeckePrimeRay.ray_prime_bin_bound F_dual.modulus ⊤ le_top F_dual.W 1 2 zero_lt_one
      F_dual.complex_support (F_dual.W.smooth ⊤)
      D_dual.t (4 / 5) τ_dual D_dual.ε D_dual.e D_dual.κ (200 * D_dual.t) 0 1
      D_dual.t_pos.le (by norm_num) hτ_pos D_dual.epsilon_pos D_dual.e_pos D_dual.e_small
      D_dual.kappa_pos (by linarith [D_dual.t_pos]) D_dual.phase_budget
  have hallow := HeckePrimeAmplitudeBins.upper_allowance_eventually
    C_ray (1 / 100) D_dual.rmin D_dual.ε D_dual.t (by norm_num) D_dual.t_pos D_dual.epsilon_gap
  intro data
  have hnp_ev := freeRow_nonprincipal_eventually F_dual.modulus ⊤ le_top
    F_dual.S F_dual.exclusions.prime (deletedBase data).inverse (1 / 100) (by norm_num)
  have hZ_gates : ∀ᶠ Z : ℝ in atTop,
      2 < Z ∧
      2 ≤ Z ^ (1 / 100 : ℝ) ∧
      2 < Z ^ τ_dual ∧
      ((ProbeHighRowFamily.conductorConstant : ℝ) * (F_dual.modulus.absNorm : ℝ)) ≤
        Z ^ D_dual.t ∧
      (3 + (3 * n_bins + 2 : ℕ) * Z ^ τ_dual) ^ 2 ≤ Z ^ (2 * D_dual.t) ∧
      (∀ j : Fin D.N, 9 < Z ^ (D_dual.ell (emb j)) ∧
        2 * (|Real.log 1| + |Real.log 2|) + 1 ≤ Real.log (Z ^ (D_dual.ell (emb j)))) := by
    have h1 : ∀ᶠ Z : ℝ in atTop, 2 ≤ Z ^ (1 / 100 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually (eventually_ge_atTop 2)
    have h2 : ∀ᶠ Z : ℝ in atTop, 2 < Z ^ τ_dual :=
      (tendsto_rpow_atTop hτ_pos).eventually (eventually_gt_atTop 2)
    have h3 : ∀ᶠ Z : ℝ in atTop,
        ((ProbeHighRowFamily.conductorConstant : ℝ) * (F_dual.modulus.absNorm : ℝ)) ≤
          Z ^ D_dual.t :=
      (tendsto_rpow_atTop D_dual.t_pos).eventually (eventually_ge_atTop _)
    have h4 : ∀ᶠ Z : ℝ in atTop,
        (3 + (3 * n_bins + 2 : ℕ) * Z ^ τ_dual) ^ 2 ≤ Z ^ (2 * D_dual.t) := by
      have hexp_gt : 0 < D_dual.t - τ_dual := by linarith [D_dual.t_pos]
      have hsub : ∀ᶠ Z : ℝ in atTop, (3 + (3 * n_bins + 2 : ℕ) : ℝ) ≤ Z ^ (D_dual.t - τ_dual) :=
        (tendsto_rpow_atTop hexp_gt).eventually (eventually_ge_atTop _)
      filter_upwards [hsub, eventually_ge_atTop (1 : ℝ)] with Z hZs hZ1
      have hZp : 0 < Z := zero_lt_one.trans_le hZ1
      have h1_le_Zt : 1 ≤ Z ^ τ_dual := Real.one_le_rpow hZ1 hτ_pos.le
      have hsum_le : 3 + (3 * n_bins + 2 : ℕ) * Z ^ τ_dual ≤ Z ^ D_dual.t := by
        calc 3 + (3 * n_bins + 2 : ℕ) * Z ^ τ_dual
            ≤ (3 + (3 * n_bins + 2 : ℕ) : ℝ) * Z ^ τ_dual := by nlinarith
          _ ≤ Z ^ (D_dual.t - τ_dual) * Z ^ τ_dual :=
              mul_le_mul_of_nonneg_right hZs (Real.rpow_nonneg hZp.le _)
          _ = Z ^ D_dual.t := by rw [← Real.rpow_add hZp]; congr 1; ring
      calc (3 + (3 * n_bins + 2 : ℕ) * Z ^ τ_dual) ^ 2
          ≤ (Z ^ D_dual.t) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_le 2
        _ = Z ^ (2 * D_dual.t) := by
            rw [← Real.rpow_natCast (Z ^ D_dual.t) 2, ← Real.rpow_mul hZp.le]; congr 1; ring
    have h5 : ∀ᶠ Z : ℝ in atTop, ∀ j : Fin D.N,
        9 < Z ^ (D_dual.ell (emb j)) ∧
          2 * (|Real.log 1| + |Real.log 2|) + 1 ≤ Real.log (Z ^ (D_dual.ell (emb j))) := by
      rw [Filter.eventually_all]
      intro j
      have hj_pos : 0 < D_dual.ell (emb j) := (D_dual.slots_bounds (emb j)).1
      let B_log := max 10 (Real.exp (2 * (|Real.log 1| + |Real.log 2|) + 1))
      filter_upwards [(tendsto_rpow_atTop hj_pos).eventually (eventually_ge_atTop B_log)] with Z hZB
      have hgt9 : 9 < Z ^ (D_dual.ell (emb j)) :=
        lt_of_lt_of_le (by dsimp [B_log]; linarith [le_max_left 10 (Real.exp (2 * (|Real.log 1| + |Real.log 2|) + 1))]) hZB
      refine ⟨hgt9, ?_⟩
      have hexp_le : Real.exp (2 * (|Real.log 1| + |Real.log 2|) + 1) ≤ Z ^ (D_dual.ell (emb j)) :=
        (le_max_right _ _).trans hZB
      exact (Real.le_log_iff_exp_le (by linarith)).mpr hexp_le
    filter_upwards [eventually_gt_atTop (2 : ℝ), h1, h2, h3, h4, h5] with Z hz0 hz1 hz2 hz3 hz4 hz5
    exact ⟨hz0, hz1, hz2, hz3, hz4, hz5⟩
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (hallow.and (hnp_ev.and hZ_gates))
  let U_ray : ℝ := max 2 (max 2 Z₀)
  refine ⟨U_ray, lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro U hU d_outer H_free hd_lo hd_hi hHf_lo hHf_hi Z_dual i_bin a _hi_lo hi_hi ha_lo ha_hi
    u hu_lo hu_hi hnext ζ hζ_re hζ_im j
  have hU_gt1 : 1 < U := (lt_of_lt_of_le one_lt_two (le_max_left _ _)).trans_le hU
  have hU_pos : 0 < U := zero_lt_one.trans hU_gt1
  have hd_pos : 0 < d_outer := by linarith only [hd_lo]
  have hexp_Zd : 1 ≤ 3 / (2 * d_outer) := (one_le_div (by positivity)).mpr (by linarith only [hd_hi])
  have hZd_ge_U : U ≤ Z_dual :=
    (Real.rpow_one U).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hU_gt1.le hexp_Zd)
  have hZd_ge_Z₀ : Z₀ ≤ Z_dual :=
    ((le_max_right 2 Z₀).trans ((le_max_right 2 _).trans hU)).trans hZd_ge_U
  obtain ⟨hallowZ, hnpZ, hZ2, hZ100, hZτ, hZcond, hZht, hZslot⟩ := hZ₀ Z_dual hZd_ge_Z₀
  have hZd1 : 1 < Z_dual := one_lt_two.trans hZ2
  have hZd_pos : 0 < Z_dual := zero_lt_one.trans hZd1
  let d_ray : ℝ := (2 / 3) * d_outer * H_free + D_dual.t
  have hd_ray_lo : 1 / 100 ≤ d_ray := by
    have ht0 := D_dual.t_pos
    dsimp only [d_ray]; nlinarith only [hd_lo, hHf_lo, ht0]
  have hd_ray_pos : 0 < d_ray := by linarith only [hd_ray_lo]
  have hd_ray_hi : d_ray ≤ 4 / 5 := by
    have ht1 := D_dual.t_small
    dsimp only [d_ray]; nlinarith only [hd_lo, hd_hi, hHf_lo, hHf_hi, ht1]
  have h2_Zd_d : 2 ≤ Z_dual ^ d_ray :=
    hZ100.trans (Real.rpow_le_rpow_of_exponent_le hZd1.le hd_ray_lo)
  let r_j : ℝ := D_dual.ell (emb j) / d_ray
  have hrj_lo : D_dual.rmin ≤ r_j := by
    dsimp only [r_j]; rw [le_div_iff₀ hd_ray_pos]
    have hb := (D_dual.slots_bounds (emb j)).2.1
    have hrmin0 := D_dual.rmin_pos
    nlinarith only [hb, hrmin0, hd_ray_hi]
  have hrj_hi : r_j ≤ D_dual.t := by
    dsimp only [r_j]; rw [div_le_iff₀ hd_ray_pos]
    have hb := (D_dual.slots_bounds (emb j)).2.2
    have ht0 := D_dual.t_pos
    nlinarith only [hb, ht0, hd_ray_lo]
  have hscale_eq : (Z_dual ^ d_ray) ^ r_j = U ^ (D.ell j / d_outer) := by
    dsimp only [Z_dual, r_j]
    rw [← Real.rpow_mul hZd_pos.le, mul_div_cancel₀ _ hd_ray_pos.ne', hemb j,
      ← Real.rpow_mul hU_pos.le]
    congr 1; field_simp [hd_pos.ne']
  have hscale_Zd : Z_dual ^ (D_dual.ell (emb j)) = U ^ (D.ell j / d_outer) := by
    dsimp only [Z_dual]; rw [hemb j, ← Real.rpow_mul hU_pos.le]; congr 1; field_simp [hd_pos.ne']
  obtain ⟨hgt9_Zd, hlog_Zd⟩ := hZslot j
  rw [hscale_Zd] at hgt9_Zd
  have hlog_eq : 2 * (|Real.log 1| + |Real.log 2|) + 1 ≤ Real.log ((Z_dual ^ d_ray) ^ r_j) := by
    rwa [hscale_eq, ← hscale_Zd]
  have hnp_ray : ∀ θ : RayQuotient.Characters F_dual.modulus ⊤,
      (HeckePrimeRay.twistedFamily F_dual.modulus ⊤ le_top (rawRow u).inverse θ).residue ≠ 1 :=
    fun θ => hnpZ u hu_lo (Sum.inr θ)
  have hmax_ray : HeckeDetectorZeros.zeroMaximum
      (HeckePrimeRay.twistedFamily F_dual.modulus ⊤ le_top (rawRow u).inverse) hnp_ray
      (3 * (i_bin + 1 : ℕ) * Z_dual ^ τ_dual) < a + 2 * D_dual.e :=
    (ProbeRayCharacterFamily.source_nonprincipal_maximum_dominates F_dual.S F_dual.exclusions.prime
      (deletedBase data).inverse u (rayCubeFamily F_dual.modulus ⊤ le_top u) hnp_ray _).trans_lt hnext
  have hcond_ray : ∀ θ : RayQuotient.Characters F_dual.modulus ⊤,
      ((HeckePrimeRay.twistedFamily F_dual.modulus ⊤ le_top (rawRow u).inverse θ).modulus.absNorm : ℝ) ≤
        Z_dual ^ d_ray := by
    intro θ
    have hc_nat := ProbeRayCharacterFamily.raw_twisted_conductor F_dual.modulus ⊤ le_top u θ
    have hc_real : ((HeckePrimeRay.twistedFamily F_dual.modulus ⊤ le_top (rawRow u).inverse θ).modulus.absNorm : ℝ) ≤
        ((ProbeHighRowFamily.conductorConstant : ℝ) * (F_dual.modulus.absNorm : ℝ)) * rowNorm u := by
      unfold rowNorm; exact_mod_cast hc_nat
    have hZd_UH : Z_dual ^ D_dual.t * U ^ H_free = Z_dual ^ d_ray := by
      have h1 : Z_dual ^ ((2 / 3) * d_outer * H_free) = U ^ H_free := by
        dsimp only [Z_dual]; rw [← Real.rpow_mul hU_pos.le]; congr 1; field_simp [hd_pos.ne']
      dsimp only [d_ray]
      rw [Real.rpow_add hZd_pos, h1, mul_comm]
    exact hc_real.trans ((mul_le_mul hZcond hu_hi (by unfold rowNorm; positivity)
      (Real.rpow_nonneg hZd_pos.le _)).trans_eq hZd_UH)
  have hfreq_ray : |ζ.im| + Z_dual ^ τ_dual / 2 ≤ (3 * i_bin + 2 : ℕ) * Z_dual ^ τ_dual := by
    have h2_le : (2 : ℝ) ≤ (3 * i_bin + 2 : ℕ) := by exact_mod_cast (show 2 ≤ 3 * i_bin + 2 by omega)
    have h5 : (3 : ℝ) / 2 ≤ (3 * i_bin + 2 : ℕ) := by linarith only [h2_le]
    have hZt_pos : 0 < Z_dual ^ τ_dual := Real.rpow_pos_of_pos hZd_pos _
    nlinarith only [h5, hZt_pos, hζ_im]
  have hht_ray : (3 + (3 * i_bin + 2 : ℕ) * Z_dual ^ τ_dual) ^ 2 ≤ (Z_dual ^ d_ray) ^ (200 * D_dual.t) := by
    have hmono : (3 * i_bin + 2 : ℕ) ≤ (3 * n_bins + 2 : ℕ) := by omega
    have hZt_nn : 0 ≤ Z_dual ^ τ_dual := Real.rpow_nonneg hZd_pos.le _
    have h1 : (3 + (3 * i_bin + 2 : ℕ) * Z_dual ^ τ_dual) ^ 2 ≤
        (3 + (3 * n_bins + 2 : ℕ) * Z_dual ^ τ_dual) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) hZt_nn) 3
    have h2 : Z_dual ^ (2 * D_dual.t) ≤ (Z_dual ^ d_ray) ^ (200 * D_dual.t) := by
      rw [← Real.rpow_mul hZd_pos.le]
      have ht0 := D_dual.t_pos
      exact Real.rpow_le_rpow_of_exponent_le hZd1.le (by nlinarith only [hd_ray_lo, ht0])
    exact (h1.trans hZht).trans h2
  rw [canonicalPrimeAmplitude_eq_rayPrimePolynomial_of_gt_nine F_dual.modulus ⊤ F_dual.W
    F_dual.complex_support u hgt9_Zd ζ, ← hscale_eq]
  have hb := hray Z_dual d_ray hZd1.le hd_ray_pos.le hd_ray_hi h2_Zd_d hZτ
    (rawRow u).inverse hnp_ray a i_bin ha_lo ha_hi hmax_ray
    r_j (1 - ζ.re) ζ.im (D_dual.rmin_pos.le.trans hrj_lo) hrj_hi
    (by rw [hζ_re]; norm_num) (by rw [hζ_re]; norm_num)
    hlog_eq hcond_ray hfreq_ray hht_ray
  have hal := hallowZ d_ray r_j ((2 * a - 1) / 2) hd_ray_lo hrj_lo
  have hcap_eq : a - 1 / 2 = (2 * a - 1) / 2 := by ring
  rw [hcap_eq] at hb
  exact hb.trans hal

/-- Eventual pairwise disjointness of `livePrimes` across `j : Fin D.N` uniformly for
`8/25 ≤ d_outer ≤ 5/6`. -/
lemma dual_livePrimes_disjoint_eventually_wide
    {Δ Δ_dual : ℝ} (D : Parameters.HighData Δ) (D_dual : Parameters.HighData Δ_dual)
    (F_dual : ProbeFinalAssembly.SourceData D_dual) :
    ∃ U_disj : ℝ, 1 < U_disj ∧ ∀ U : ℝ, U_disj ≤ U →
      ∀ {d_outer : ℝ}, 8 / 25 ≤ d_outer → d_outer ≤ 5 / 6 →
      ((Finset.univ : Finset (Fin D.N)) : Set (Fin D.N)).PairwiseDisjoint
        (fun j => InverseInitialPhysicalSlots.livePrimes F_dual.modulus ⊤ F_dual.W 2
          (U ^ (D.ell j / d_outer))) := by
  have hev : ∀ᶠ U : ℝ in atTop, ∀ p : Fin D.N × Fin D.N,
      p.1 ≠ p.2 → 2 ≤ U ^ |D.ell p.1 - D.ell p.2| := by
    rw [Filter.eventually_all]
    rintro ⟨j₁, j₂⟩
    by_cases hne : j₁ = j₂
    · subst hne; exact Filter.Eventually.of_forall (fun _ h => (h rfl).elim)
    · have hpos : 0 < |D.ell j₁ - D.ell j₂| :=
        abs_pos.mpr (sub_ne_zero.mpr (D.slots_injective.ne hne))
      exact ((tendsto_rpow_atTop hpos).eventually (eventually_ge_atTop 2)).mono
        (fun _ h _ => h)
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hev
  refine ⟨max 2 U₀, lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro U hU d_outer hd_lo hd_hi j₁ _ j₂ _ hne
  have hU1 : 1 < U := (lt_of_lt_of_le one_lt_two (le_max_left _ _)).trans_le hU
  have hU_pos : 0 < U := zero_lt_one.trans hU1
  have hd_pos : 0 < d_outer := by linarith only [hd_lo]
  have hsep : 2 ≤ U ^ (|D.ell j₁ - D.ell j₂| / d_outer) := by
    have h1 := hU₀ U ((le_max_right 2 U₀).trans hU) (j₁, j₂) hne
    have hexp : |D.ell j₁ - D.ell j₂| ≤ |D.ell j₁ - D.ell j₂| / d_outer := by
      rw [le_div_iff₀ hd_pos]
      have habs0 : 0 ≤ |D.ell j₁ - D.ell j₂| := abs_nonneg _
      nlinarith only [habs0, hd_hi]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hU1.le hexp)
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro P hP₁ hP₂
  have hw₁ : F_dual.w ((P.absNorm : ℝ) / U ^ (D.ell j₁ / d_outer)) ≠ 0 := by
    have hm : F_dual.W ((P.absNorm : ℝ) / U ^ (D.ell j₁ / d_outer)) ≠ 0 :=
      (Finset.mem_filter.mp hP₁).2
    rw [F_dual.complex_eq] at hm
    exact Complex.ofReal_ne_zero.mp hm
  have hw₂ : F_dual.w ((P.absNorm : ℝ) / U ^ (D.ell j₂ / d_outer)) ≠ 0 := by
    have hm : F_dual.W ((P.absNorm : ℝ) / U ^ (D.ell j₂ / d_outer)) ≠ 0 :=
      (Finset.mem_filter.mp hP₂).2
    rw [F_dual.complex_eq] at hm
    exact Complex.ofReal_ne_zero.mp hm
  have hI₁ := F_dual.support hw₁
  have hI₂ := F_dual.support hw₂
  have hX₁_pos : 0 < U ^ (D.ell j₁ / d_outer) := Real.rpow_pos_of_pos hU_pos _
  have hX₂_pos : 0 < U ^ (D.ell j₂ / d_outer) := Real.rpow_pos_of_pos hU_pos _
  have hN₁_lo : U ^ (D.ell j₁ / d_outer) < (P.absNorm : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ hX₁_pos).mp hI₁.1
  have hN₁_hi : (P.absNorm : ℝ) < 2 * U ^ (D.ell j₁ / d_outer) := (div_lt_iff₀ hX₁_pos).mp hI₁.2
  have hN₂_lo : U ^ (D.ell j₂ / d_outer) < (P.absNorm : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ hX₂_pos).mp hI₂.1
  have hN₂_hi : (P.absNorm : ℝ) < 2 * U ^ (D.ell j₂ / d_outer) := (div_lt_iff₀ hX₂_pos).mp hI₂.2
  rcases lt_trichotomy (D.ell j₁) (D.ell j₂) with hlt | heq | hgt
  · have habs : |D.ell j₁ - D.ell j₂| = D.ell j₂ - D.ell j₁ := by
      rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    have hmul : 2 * U ^ (D.ell j₁ / d_outer) ≤ U ^ (D.ell j₂ / d_outer) := by
      calc 2 * U ^ (D.ell j₁ / d_outer)
          ≤ U ^ (|D.ell j₁ - D.ell j₂| / d_outer) * U ^ (D.ell j₁ / d_outer) :=
            mul_le_mul_of_nonneg_right hsep hX₁_pos.le
        _ = U ^ (D.ell j₂ / d_outer) := by
            rw [← Real.rpow_add hU_pos, habs]; congr 1; ring
    linarith only [hN₁_hi, hN₂_lo, hmul]
  · exact hne (D.slots_injective heq)
  · have habs : |D.ell j₁ - D.ell j₂| = D.ell j₁ - D.ell j₂ := abs_of_pos (sub_pos.mpr hgt)
    have hmul : 2 * U ^ (D.ell j₂ / d_outer) ≤ U ^ (D.ell j₁ / d_outer) := by
      calc 2 * U ^ (D.ell j₂ / d_outer)
          ≤ U ^ (|D.ell j₁ - D.ell j₂| / d_outer) * U ^ (D.ell j₂ / d_outer) :=
            mul_le_mul_of_nonneg_right hsep hX₂_pos.le
        _ = U ^ (D.ell j₁ / d_outer) := by
            rw [← Real.rpow_add hU_pos, habs]; congr 1; ring
    linarith only [hN₂_hi, hN₁_lo, hmul]

/-- Pointwise buffered `HeckeDyadic.polynomial` bound in Case 3 uniformly across
`8/25 ≤ d_outer ≤ 5/6` (`Z_dual ≤ U ^ 5`). -/
theorem dual_case3_pointwise_polynomial_bound_wide
    {Δ_dual : ℝ} (D_dual : Parameters.HighData Δ_dual)
    (F_dual : ProbeFinalAssembly.SourceData D_dual)
    (wFresh : 𝓢(ℝ, ℂ)) {af bf B_w : ℝ} (haf : 0 < af) (habf : af ≤ bf) (hBw0 : 0 ≤ B_w)
    (hs_w : Function.support (wFresh : ℝ → ℂ) ⊆ Set.Icc af bf) (hBw : ∀ y, ‖wFresh y‖ ≤ B_w)
    {τ_dual : ℝ} (hτ_pos : 0 < τ_dual) (_hτ_le : 2 * τ_dual ≤ D_dual.t)
    (n_bins : ℕ) :
    ∃ J_c3 : ℕ, ∀ data : RowData, ∃ C_pol U_pol : ℝ, 0 < C_pol ∧ 1 < U_pol ∧
      ∀ U : ℝ, U_pol ≤ U →
      ∀ {d_outer H_free r_unm X' : ℝ},
        8 / 25 ≤ d_outer → d_outer ≤ 5 / 6 →
        H_free ≤ 1 → -(1 / 10000 : ℝ) ≤ r_unm → r_unm ≤ 1 →
        0 < X' → X' ≤ U ^ r_unm →
      let Z_dual := U ^ (3 / (2 * d_outer))
      ∀ {i_bin : ℕ} {a : ℝ}, 1 ≤ i_bin → i_bin ≤ n_bins →
        51 / 100 ≤ a → a ≤ 1 →
      ∀ u : FreeRow, Z_dual ^ (1 / 100 : ℝ) ≤ rowNorm u → rowNorm u ≤ U ^ H_free →
        detectorMaximum
          (sourceDetectorFamily F_dual.S F_dual.exclusions.prime (deletedBase data).inverse u
            (rayCubeFamily F_dual.modulus ⊤ le_top u))
          (3 * (i_bin + 1 : ℕ) * Z_dual ^ τ_dual) < a + 2 * D_dual.e →
      ∀ s : ℝ,
        ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
          (childLogTest wFresh s) X' 0 0‖ ^ 2 ≤
          C_pol * U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) *
            (1 + |s|) ^ (2 * J_c3) := by
  letI : Fintype (RayQuotient.Characters F_dual.modulus ⊤) := Fintype.ofFinite _
  have hbf_pos : 0 < bf := haf.trans_le habf
  obtain ⟨C_buf, hC_buf, hbuf⟩ :=
    HeckeDyadic.buffered_polynomial_bound D_dual.e D_dual.t D_dual.e_pos D_dual.e_small D_dual.t_pos
  let n_rect : ℕ := ⌈(4 : ℝ) / τ_dual⌉₊ + 2
  obtain ⟨C_m2, hC_m2, hm2⟩ :=
    mellin_childLogTest_strip_decay wFresh haf hs_w (wFresh.smooth ⊤) 0 2 2
  obtain ⟨C_mn, hC_mn, hmn⟩ :=
    mellin_childLogTest_strip_decay wFresh haf hs_w (wFresh.smooth ⊤) 0 2 (n_rect + 2)
  let J_c3 : ℕ := n_rect + 2
  refine ⟨J_c3, ?_⟩
  intro data
  let η_base := (deletedBase data).inverse
  have hnp_ev := freeRow_nonprincipal_eventually F_dual.modulus ⊤ le_top
    F_dual.S F_dual.exclusions.prime η_base (1 / 100) (by norm_num)
  have hZ_extra : ∀ᶠ Z : ℝ in atTop,
      2 < Z ^ τ_dual ∧
      (3 + (3 * n_bins + 2 : ℕ) * Z ^ τ_dual) ≤ Z ^ D_dual.t := by
    have h1 : ∀ᶠ Z : ℝ in atTop, 2 < Z ^ τ_dual :=
      (tendsto_rpow_atTop hτ_pos).eventually (eventually_gt_atTop 2)
    have h2 : ∀ᶠ Z : ℝ in atTop, (3 + (3 * n_bins + 2 : ℕ) : ℝ) ≤ Z ^ (D_dual.t - τ_dual) :=
      (tendsto_rpow_atTop (by linarith [D_dual.t_pos])).eventually (eventually_ge_atTop _)
    filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with Z hz1 hz2 hz_ge1
    have hZp : 0 < Z := zero_lt_one.trans_le hz_ge1
    have hZt1 : 1 ≤ Z ^ τ_dual := Real.one_le_rpow hz_ge1 hτ_pos.le
    refine ⟨hz1, ?_⟩
    calc (3 + (3 * n_bins + 2 : ℕ) * Z ^ τ_dual)
        ≤ (3 + (3 * n_bins + 2 : ℕ) : ℝ) * Z ^ τ_dual := by nlinarith
      _ ≤ Z ^ (D_dual.t - τ_dual) * Z ^ τ_dual :=
          mul_le_mul_of_nonneg_right hz2 (Real.rpow_nonneg hZp.le _)
      _ = Z ^ D_dual.t := by rw [← Real.rpow_add hZp]; congr 1; ring
  obtain ⟨Z_np, hZ_np⟩ := eventually_atTop.mp (hnp_ev.and hZ_extra)
  let U_pol : ℝ := max 2 Z_np
  have hU_pol1 : 1 < U_pol := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  let D_excl := idealDivisors F_dual.modulus
  let C_excl : ℝ := (D_excl.card : ℝ) ^ 2 + 1
  have hCexcl_pos : 0 < C_excl := by
    have : 0 ≤ (D_excl.card : ℝ) ^ 2 := sq_nonneg _
    dsimp only [C_excl]; linarith
  let C_S_cond : ℝ := C_buf *
    (2 * (ProbeRowRadicalConductor.fixedConductorConstant F_dual.S : ℝ) ^ 2) ^ D_dual.t *
    (η_base.modulus.absNorm : ℝ) ^ (2 * D_dual.t)
  have hCS_nn : 0 ≤ C_S_cond :=
    mul_nonneg (mul_nonneg hC_buf.le (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let M_coef : ℝ := C_m2 * (C_S_cond + 1) + 4 * C_mn * (C_S_cond + 1) +
    C_mn * |HeckeReciprocalBound.bound 2| + 1
  have hMcoef_pos : 0 < M_coef := by
    have : 0 ≤ C_mn * |HeckeReciprocalBound.bound 2| := mul_nonneg hC_mn.le (abs_nonneg _)
    dsimp only [M_coef]; nlinarith [hC_m2, hC_mn, hCS_nn]
  let C_pol_1 : ℝ := bf * (B_w * 49 * (1 + bf) ^ 2) ^ 2 + M_coef ^ 2
  have hCpol1_pos : 0 < C_pol_1 := by
    have : 0 ≤ bf * (B_w * 49 * (1 + bf) ^ 2) ^ 2 := mul_nonneg hbf_pos.le (sq_nonneg _)
    dsimp only [C_pol_1]; nlinarith [sq_pos_of_pos hMcoef_pos]
  let C_pol : ℝ := C_excl * C_pol_1
  refine ⟨C_pol, U_pol, mul_pos hCexcl_pos hCpol1_pos, hU_pol1, ?_⟩
  intro U hU d_outer H_free r_unm X' hd_lo hd_hi hHf_hi hrunm_lo hrunm1 hX' hX'_le
    Z_dual i_bin a _hi_lo hi_hi ha_lo ha_hi u hu_lo hu_hi hnext s
  have hU1 : 1 < U := hU_pol1.trans_le hU
  have hU_pos : 0 < U := zero_lt_one.trans hU1
  have hd_pos : 0 < d_outer := by linarith only [hd_lo]
  have hexp_Zd : 1 ≤ 3 / (2 * d_outer) := (one_le_div (by positivity)).mpr (by linarith only [hd_hi])
  have hZd_ge_U : U ≤ Z_dual :=
    (Real.rpow_one U).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_Zd)
  have hZd_np : Z_np ≤ Z_dual := ((le_max_right 2 Z_np).trans hU).trans hZd_ge_U
  obtain ⟨hnpZ, hZd_τ2, hZd_ht⟩ := hZ_np Z_dual hZd_np
  have hZd1 : 1 < Z_dual := hU1.trans_le hZd_ge_U
  have hZd_pos : 0 < Z_dual := zero_lt_one.trans hZd1
  have hchild_supp : ∀ y, childLogTest wFresh s y ≠ 0 → y ≤ bf :=
    fun y hy => (hs_w (fun hz => hy (by simp only [childLogTest, hz, zero_mul]))).2
  have hchild_supp_Icc : Function.support (childLogTest wFresh s) ⊆ Set.Icc af bf :=
    fun y hy => hs_w (fun hz => hy (by simp only [childLogTest, hz, zero_mul]))
  have hchild_sm : ContDiff ℝ ∞ (childLogTest wFresh s) :=
    InverseInitialOriginalHeight.child_smooth wFresh af bf haf hs_w (wFresh.smooth ⊤) s
  have hchild_norm : ∀ y, ‖childLogTest wFresh s y‖ ≤ B_w := by
    intro y; unfold childLogTest; rw [norm_mul, kernelLogPhase_norm, mul_one]; exact hBw y
  have h1s_J : 1 ≤ (1 + |s|) ^ (2 * J_c3) := by
    have habs0 := abs_nonneg s
    exact one_le_pow₀ (by linarith only [habs0])
  let fam_u := sourceDetectorFamily F_dual.S F_dual.exclusions.prime η_base u
    (rayCubeFamily F_dual.modulus ⊤ le_top u)
  have hnp_u : ∀ k_lbl, (fam_u k_lbl).residue ≠ 1 := hnpZ u hu_lo
  have hmax_u : HeckeDetectorZeros.zeroMaximum fam_u hnp_u (3 * (i_bin + 1 : ℕ) * Z_dual ^ τ_dual) <
      a + 2 * D_dual.e :=
    (zeroMaximum_le_detectorMaximum fam_u hnp_u _).trans_lt hnext
  have hdecomp := polynomial_norm_sq_le_excludePrimes_sum (targetRow η_base u)
    F_dual.S F_dual.exclusions.prime (childLogTest wFresh s) hX' hchild_supp
  change ‖HeckeDyadic.polynomial (targetRow η_base u) true (childLogTest wFresh s) X' 0 0‖ ^ 2 ≤
    (D_excl.card : ℝ) * ∑ j_ex ∈ D_excl,
      ‖HeckeDyadic.polynomial (fam_u (Sum.inl false)) true (childLogTest wFresh s)
        (X' / (j_ex.absNorm : ℝ)) 0 0‖ ^ 2 at hdecomp
  have he_pos := D_dual.e_pos
  have he_small := D_dual.e_small
  have ht_pos := D_dual.t_pos
  have ht_small := D_dual.t_small
  have hj_bound : ∀ j_ex ∈ D_excl,
      ‖HeckeDyadic.polynomial (fam_u (Sum.inl false)) true (childLogTest wFresh s)
        (X' / (j_ex.absNorm : ℝ)) 0 0‖ ^ 2 ≤
      C_pol_1 * U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) *
        (1 + |s|) ^ (2 * J_c3) := by
    intro j_ex hj_ex
    let X'' := X' / (j_ex.absNorm : ℝ)
    have hj_ge1 : 1 ≤ (j_ex.absNorm : ℝ) := by
      have hj0 : j_ex ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne F_dual.modulus)
        ((mem_idealDivisors (NeZero.ne F_dual.modulus)).mp hj_ex)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj0)
    have hX''_pos : 0 < X'' := div_pos hX' (zero_lt_one.trans_le hj_ge1)
    have hX''_le : X'' ≤ U ^ r_unm := (div_le_self hX'.le hj_ge1).trans hX'_le
    have h1_le_Uexp : 1 ≤ U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) := by
      apply Real.one_le_rpow hU1.le
      have h1 : -(1 / 10000 : ℝ) ≤ (2 * a - 1) * r_unm := by
        rcases le_total 0 r_unm with hrp | hrn
        · have hnn := mul_nonneg (show 0 ≤ 2 * a - 1 by linarith only [ha_lo]) hrp
          linarith only [hnn]
        · have hnp := mul_le_mul_of_nonpos_right (show 2 * a - 1 ≤ 1 by linarith only [ha_hi]) hrn
          linarith only [hnp, hrunm_lo]
      linarith only [h1, he_pos, ht_pos]
    by_cases hlt'' : bf * X'' < 1
    · rw [polynomial_eq_zero_of_mul_lt_one _ _ hX''_pos hchild_supp hlt'', norm_zero, sq, zero_mul]
      exact mul_nonneg (mul_nonneg hCpol1_pos.le (Real.rpow_nonneg hU_pos.le _)) (by positivity)
    · by_cases hX''1 : X'' < 1
      · have hbfX'' : 1 ≤ bf * X'' := not_lt.mp hlt''
        have h2 : ‖HeckeDyadic.polynomial (fam_u (Sum.inl false)) true (childLogTest wFresh s) X'' 0 0‖ ^ 2 ≤
            C_pol_1 := by
          have hb1 := polynomial_unit_scale_norm_sq_le (fam_u (Sum.inl false))
            (childLogTest wFresh s) hX''_pos hbf_pos.le hBw0 hchild_supp hchild_norm hbfX'' hX''1.le
          have hsqM := sq_nonneg M_coef
          dsimp only [C_pol_1]; linarith only [hb1, hsqM]
        calc _ ≤ C_pol_1 * 1 * 1 := by rw [mul_one, mul_one]; exact h2
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h1_le_Uexp hCpol1_pos.le) h1s_J
              zero_le_one (mul_nonneg hCpol1_pos.le (Real.rpow_nonneg hU_pos.le _))
      · have hX''_ge1 : 1 ≤ X'' := not_lt.mp hX''1
        let T_dual := Z_dual ^ τ_dual
        have hT_pos : 0 < T_dual := Real.rpow_pos_of_pos hZd_pos _
        have hfreq0 : |(0 : ℝ)| + T_dual ≤ (3 * i_bin + 2 : ℕ) * T_dual := by
          rw [abs_zero, zero_add]
          have h1_le : (1 : ℝ) ≤ (3 * i_bin + 2 : ℕ) := by exact_mod_cast (show 1 ≤ 3 * i_bin + 2 by omega)
          exact le_mul_of_one_le_left hT_pos.le h1_le
        have hm2_line : ∀ t : ℝ,
            (1 + |t|) ^ 2 * ‖mellin (childLogTest wFresh s) (((a + 6 * D_dual.e - 0 : ℝ) : ℂ) + t * Complex.I)‖ ≤
              C_m2 * (1 + |s|) ^ 2 :=
          fun t => hm2 s (a + 6 * D_dual.e - 0) ⟨by linarith only [ha_lo, he_pos], by linarith only [ha_hi, he_small]⟩ t
        have hmn_strip : ∀ x ∈ Set.Icc (a + 6 * D_dual.e - 0) (2 - 0), ∀ t : ℝ,
            (1 + |t|) ^ (n_rect + 2) * ‖mellin (childLogTest wFresh s) ((x : ℂ) + t * Complex.I)‖ ≤
              C_mn * (1 + |s|) ^ (n_rect + 2) :=
          fun x hx t => hmn s x ⟨by linarith only [hx.1, ha_lo, he_pos], by linarith only [hx.2]⟩ t
        have hb_pol := hbuf fam_u hnp_u T_dual a i_bin hZd_τ2 ha_lo ha_hi hmax_u
          (Sum.inl false) true (childLogTest wFresh s) af bf haf hchild_supp_Icc hchild_sm
          X'' 0 0 T_dual (C_m2 * (1 + |s|) ^ 2) (C_mn * (1 + |s|) ^ (n_rect + 2)) n_rect
          hX''_ge1 hT_pos.le hfreq0 (by positivity) (by positivity) hm2_line hmn_strip
        let H_ht := (3 * i_bin + 2 : ℕ) * T_dual
        have hK_le : C_buf * (HeckeReciprocalGrowth.presentationComplexity (fam_u (Sum.inl false)) H_ht) ^ D_dual.t ≤
            (C_S_cond + 1) * U ^ (8 * D_dual.t) := by
          have htcp := ProbeHighRowFamily.target_complexity_power_bound F_dual.S F_dual.exclusions.prime
            η_base u H_ht D_dual.t (by positivity) ht_pos.le
          have hu_le_U : rowNorm u ^ (2 * D_dual.t) ≤ U ^ (2 * D_dual.t) :=
            Real.rpow_le_rpow (by unfold rowNorm; positivity)
              (hu_hi.trans ((Real.rpow_le_rpow_of_exponent_le hU1.le hHf_hi).trans_eq (Real.rpow_one U)))
              (by linarith only [ht_pos])
          have hht_le_U : (3 + H_ht) ^ (2 * D_dual.t) ≤ U ^ (6 * D_dual.t) := by
            have hmono : (3 * i_bin + 2 : ℕ) ≤ (3 * n_bins + 2 : ℕ) := by omega
            have h1 : 3 + H_ht ≤ Z_dual ^ D_dual.t :=
              (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hmono) hT_pos.le) 3).trans hZd_ht
            have hZd_U5 : Z_dual ≤ U ^ (5 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hU1.le ((div_le_iff₀ (by positivity)).mpr (by linarith only [hd_lo]))
            have h2 : 3 + H_ht ≤ U ^ (5 * D_dual.t) :=
              h1.trans ((Real.rpow_le_rpow hZd_pos.le hZd_U5 ht_pos.le).trans_eq
                (by rw [← Real.rpow_mul hU_pos.le]))
            have h3_ge1 : (1 : ℝ) ≤ 3 + H_ht := by
              have hnn : 0 ≤ H_ht := by dsimp only [H_ht]; positivity
              linarith only [hnn]
            exact (Real.rpow_le_rpow_of_exponent_le h3_ge1 (show 2 * D_dual.t ≤ 1 by linarith only [ht_small])).trans
              ((Real.rpow_one _).trans_le (h2.trans (Real.rpow_le_rpow_of_exponent_le hU1.le (by linarith only [ht_pos]))))
          calc C_buf * (HeckeReciprocalGrowth.presentationComplexity (fam_u (Sum.inl false)) H_ht) ^ D_dual.t
              ≤ C_buf * ((2 * (ProbeRowRadicalConductor.fixedConductorConstant F_dual.S : ℝ) ^ 2) ^ D_dual.t *
                  (η_base.modulus.absNorm : ℝ) ^ (2 * D_dual.t) *
                  rowNorm u ^ (2 * D_dual.t) * (3 + H_ht) ^ (2 * D_dual.t)) :=
                mul_le_mul_of_nonneg_left htcp hC_buf.le
            _ = C_S_cond * (rowNorm u ^ (2 * D_dual.t) * (3 + H_ht) ^ (2 * D_dual.t)) := by
                dsimp only [C_S_cond]; ring
            _ ≤ (C_S_cond + 1) * (U ^ (2 * D_dual.t) * U ^ (6 * D_dual.t)) :=
                mul_le_mul (by linarith only [hCS_nn])
                  (mul_le_mul hu_le_U hht_le_U
                    (Real.rpow_nonneg (by dsimp only [H_ht]; positivity) _)
                    (Real.rpow_nonneg hU_pos.le _))
                  (mul_nonneg (Real.rpow_nonneg (by unfold rowNorm; positivity) _)
                    (Real.rpow_nonneg (by dsimp only [H_ht]; positivity) _))
                  (by linarith only [hCS_nn])
            _ = (C_S_cond + 1) * U ^ (8 * D_dual.t) := by
                rw [← Real.rpow_add hU_pos]; congr 2; ring
        have htail_U : (X'') ^ (3 / 2 : ℝ) / (1 + T_dual) ^ n_rect ≤ U ^ (-2 : ℝ) := by
          have hX''_U : X'' ≤ U := hX''_le.trans ((Real.rpow_le_rpow_of_exponent_le hU1.le hrunm1).trans_eq (Real.rpow_one U))
          have hX''_32 : (X'') ^ (3 / 2 : ℝ) ≤ U ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hX''_pos.le hX''_U (by norm_num)
          have hU_τ : U ^ τ_dual ≤ 1 + T_dual := by
            have h1 : U ^ τ_dual ≤ T_dual := Real.rpow_le_rpow hU_pos.le hZd_ge_U hτ_pos.le
            linarith only [h1]
          have hpow_T : U ^ (4 : ℝ) ≤ (1 + T_dual) ^ n_rect := by
            have hnr_ge : 4 ≤ τ_dual * (n_rect : ℝ) := by
              have h1 : (4 : ℝ) / τ_dual ≤ (⌈(4 : ℝ) / τ_dual⌉₊ : ℝ) := Nat.le_ceil _
              have h2 : (⌈(4 : ℝ) / τ_dual⌉₊ : ℝ) ≤ (n_rect : ℝ) := by
                dsimp only [n_rect]; exact_mod_cast Nat.le_add_right _ 2
              have h3 := (div_le_iff₀ hτ_pos).mp (h1.trans h2)
              linarith only [h3]
            calc U ^ (4 : ℝ) ≤ U ^ (τ_dual * (n_rect : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hU1.le hnr_ge
              _ = (U ^ τ_dual) ^ n_rect := by rw [Real.rpow_mul hU_pos.le, Real.rpow_natCast]
              _ ≤ (1 + T_dual) ^ n_rect := pow_le_pow_left₀ (Real.rpow_nonneg hU_pos.le _) hU_τ n_rect
          calc (X'') ^ (3 / 2 : ℝ) / (1 + T_dual) ^ n_rect
              ≤ U ^ (3 / 2 : ℝ) / U ^ (4 : ℝ) :=
                div_le_div₀ (Real.rpow_nonneg hU_pos.le _) hX''_32 (Real.rpow_pos_of_pos hU_pos _) hpow_T
            _ = U ^ ((3 / 2 : ℝ) - 4) := (Real.rpow_sub hU_pos _ _).symm
            _ ≤ U ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1.le (by norm_num)
        have hmain_exp : (X'') ^ (a + 6 * D_dual.e - 1 / 2) * U ^ (8 * D_dual.t) ≤
            U ^ (((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t) / 2) := by
          have hpos_a : 0 ≤ a + 6 * D_dual.e - 1 / 2 := by linarith only [ha_lo, he_pos]
          calc (X'') ^ (a + 6 * D_dual.e - 1 / 2) * U ^ (8 * D_dual.t)
              ≤ (U ^ r_unm) ^ (a + 6 * D_dual.e - 1 / 2) * U ^ (8 * D_dual.t) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hX''_pos.le hX''_le hpos_a)
                  (Real.rpow_nonneg hU_pos.le _)
            _ = U ^ (r_unm * (a + 6 * D_dual.e - 1 / 2) + 8 * D_dual.t) := by
                rw [← Real.rpow_mul hU_pos.le, ← Real.rpow_add hU_pos]
            _ ≤ _ := by
                apply Real.rpow_le_rpow_of_exponent_le hU1.le
                have hr_e : r_unm * (6 * D_dual.e) ≤ 6 * D_dual.e :=
                  mul_le_of_le_one_left (by linarith only [he_pos]) hrunm1
                have hlin : r_unm * (a + 6 * D_dual.e - 1 / 2) =
                    (2 * a - 1) * r_unm / 2 + r_unm * (6 * D_dual.e) := by ring
                linarith only [hlin, hr_e, ht_pos]
        have htail_exp : U ^ (-2 : ℝ) * U ^ (8 * D_dual.t) ≤
            U ^ (((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t) / 2) := by
          rw [← Real.rpow_add hU_pos]
          apply Real.rpow_le_rpow_of_exponent_le hU1.le
          have hm1 : -1 ≤ (2 * a - 1) * r_unm := by
            rcases le_total 0 r_unm with hp | hn
            · have hnn := mul_nonneg (show 0 ≤ 2 * a - 1 by linarith only [ha_lo]) hp
              linarith only [hnn]
            · have hnp := mul_le_mul_of_nonpos_right (show 2 * a - 1 ≤ 1 by linarith only [ha_hi]) hn
              linarith only [hnp, hrunm_lo]
          linarith only [hm1, ht_pos, he_pos]
        have hnorm_1 : ‖HeckeDyadic.polynomial (fam_u (Sum.inl false)) true (childLogTest wFresh s) X'' 0 0‖ ≤
            M_coef * U ^ (((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t) / 2) *
              (1 + |s|) ^ J_c3 := by
          have habs0 := abs_nonneg s
          have h1s_2 : (1 + |s|) ^ 2 ≤ (1 + |s|) ^ J_c3 :=
            pow_le_pow_right₀ (by linarith only [habs0]) (by dsimp only [J_c3, n_rect]; omega)
          have h2a_abs : |2 - a - 6 * D_dual.e| ≤ 2 :=
            abs_le.mpr ⟨by linarith only [ha_hi, he_small], by linarith only [ha_lo, he_pos]⟩
          have hpi_pos : 0 < Real.pi := Real.pi_pos
          let U_half := U ^ (((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t) / 2)
          let S_pow := (1 + |s|) ^ J_c3
          have hUh_pos : 0 < U_half := Real.rpow_pos_of_pos hU_pos _
          have hSp_pos : 0 < S_pow := by dsimp only [S_pow]; positivity
          let K_act := C_buf * (HeckeReciprocalGrowth.presentationComplexity (fam_u (Sum.inl false)) H_ht) ^ D_dual.t
          have hK_nn : 0 ≤ K_act := mul_nonneg hC_buf.le (Real.rpow_nonneg (by
            unfold HeckeReciprocalGrowth.presentationComplexity HeckeLogarithmic.complexity; positivity) _)
          have ht1 : C_m2 * (1 + |s|) ^ 2 * (X'') ^ (a + 6 * D_dual.e - 1 / 2) * K_act * Real.pi ≤
              C_m2 * (C_S_cond + 1) * U_half * S_pow * (2 * Real.pi) := by
            have hp1 : (X'') ^ (a + 6 * D_dual.e - 1 / 2) * K_act ≤ (C_S_cond + 1) * U_half := by
              calc (X'') ^ (a + 6 * D_dual.e - 1 / 2) * K_act
                  ≤ (X'') ^ (a + 6 * D_dual.e - 1 / 2) * ((C_S_cond + 1) * U ^ (8 * D_dual.t)) :=
                    mul_le_mul_of_nonneg_left hK_le (Real.rpow_nonneg hX''_pos.le _)
                _ = (C_S_cond + 1) * ((X'') ^ (a + 6 * D_dual.e - 1 / 2) * U ^ (8 * D_dual.t)) := by ring
                _ ≤ (C_S_cond + 1) * U_half := mul_le_mul_of_nonneg_left hmain_exp (by linarith only [hCS_nn])
            have hp2 : C_m2 * (1 + |s|) ^ 2 ≤ C_m2 * S_pow := mul_le_mul_of_nonneg_left h1s_2 hC_m2.le
            have hp3 := mul_le_mul hp2 hp1 (mul_nonneg (Real.rpow_nonneg hX''_pos.le _) hK_nn)
              (mul_nonneg hC_m2.le hSp_pos.le)
            calc C_m2 * (1 + |s|) ^ 2 * (X'') ^ (a + 6 * D_dual.e - 1 / 2) * K_act * Real.pi
                = ((C_m2 * (1 + |s|) ^ 2) * ((X'') ^ (a + 6 * D_dual.e - 1 / 2) * K_act)) * Real.pi := by ring
              _ ≤ ((C_m2 * S_pow) * ((C_S_cond + 1) * U_half)) * (2 * Real.pi) :=
                  mul_le_mul hp3 (by linarith only [hpi_pos]) hpi_pos.le
                    (mul_nonneg (mul_nonneg hC_m2.le hSp_pos.le) (mul_nonneg (by linarith only [hCS_nn]) hUh_pos.le))
              _ = C_m2 * (C_S_cond + 1) * U_half * S_pow * (2 * Real.pi) := by ring
          have ht2 : 2 * (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect) * |2 - a - 6 * D_dual.e| ≤
              4 * C_mn * (C_S_cond + 1) * U_half * S_pow * (2 * Real.pi) := by
            have hp1 : (X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect ≤ (C_S_cond + 1) * U_half := by
              calc (X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect
                  = ((X'') ^ (3 / 2 : ℝ) / (1 + T_dual) ^ n_rect) * K_act := by ring
                _ ≤ U ^ (-2 : ℝ) * ((C_S_cond + 1) * U ^ (8 * D_dual.t)) :=
                    mul_le_mul htail_U hK_le hK_nn (Real.rpow_nonneg hU_pos.le _)
                _ = (C_S_cond + 1) * (U ^ (-2 : ℝ) * U ^ (8 * D_dual.t)) := by ring
                _ ≤ (C_S_cond + 1) * U_half := mul_le_mul_of_nonneg_left htail_exp (by linarith only [hCS_nn])
            have hpi3 := Real.pi_gt_three
            have h2pi_gt1 : 1 ≤ 2 * Real.pi := by linarith only [hpi3]
            have hp2 : C_mn * S_pow * ((X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect) ≤
                C_mn * (C_S_cond + 1) * U_half * S_pow := by
              calc _ ≤ C_mn * S_pow * ((C_S_cond + 1) * U_half) :=
                    mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC_mn.le hSp_pos.le)
                _ = _ := by ring
            calc 2 * (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect) * |2 - a - 6 * D_dual.e|
                = (2 * |2 - a - 6 * D_dual.e|) * (C_mn * S_pow * ((X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect)) := by ring
              _ ≤ 4 * (C_mn * (C_S_cond + 1) * U_half * S_pow) :=
                  mul_le_mul (by linarith only [h2a_abs]) hp2
                    (mul_nonneg (mul_nonneg hC_mn.le hSp_pos.le)
                      (div_nonneg (mul_nonneg (Real.rpow_nonneg hX''_pos.le _) hK_nn) (by positivity)))
                    (by norm_num)
              _ ≤ 4 * C_mn * (C_S_cond + 1) * U_half * S_pow * (2 * Real.pi) := by
                  have hprod_nn : 0 ≤ 4 * C_mn * (C_S_cond + 1) * U_half * S_pow :=
                    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hCS_nn])) hUh_pos.le) hSp_pos.le
                  calc 4 * (C_mn * (C_S_cond + 1) * U_half * S_pow)
                      = 4 * C_mn * (C_S_cond + 1) * U_half * S_pow * 1 := by ring
                    _ ≤ 4 * C_mn * (C_S_cond + 1) * U_half * S_pow * (2 * Real.pi) :=
                        mul_le_mul_of_nonneg_left h2pi_gt1 hprod_nn
          have ht3 : (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * HeckeReciprocalBound.bound 2) / (1 + T_dual) ^ n_rect * Real.pi ≤
              C_mn * |HeckeReciprocalBound.bound 2| * U_half * S_pow * (2 * Real.pi) := by
            have hU8_ge1 : 1 ≤ U ^ (8 * D_dual.t) := Real.one_le_rpow hU1.le (by linarith only [ht_pos])
            have hp1 : (X'') ^ (3 / 2 : ℝ) / (1 + T_dual) ^ n_rect ≤ U_half :=
              htail_U.trans ((le_mul_of_one_le_right (Real.rpow_nonneg hU_pos.le _) hU8_ge1).trans htail_exp)
            calc (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * HeckeReciprocalBound.bound 2) / (1 + T_dual) ^ n_rect * Real.pi
                ≤ (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * |HeckeReciprocalBound.bound 2|) / (1 + T_dual) ^ n_rect * Real.pi := by
                  gcongr; exact le_abs_self _
              _ = C_mn * |HeckeReciprocalBound.bound 2| * S_pow * ((X'') ^ (3 / 2 : ℝ) / (1 + T_dual) ^ n_rect) * Real.pi := by ring
              _ ≤ C_mn * |HeckeReciprocalBound.bound 2| * S_pow * U_half * (2 * Real.pi) := by
                  apply mul_le_mul (mul_le_mul_of_nonneg_left hp1
                    (mul_nonneg (mul_nonneg hC_mn.le (abs_nonneg _)) hSp_pos.le)) (by linarith only [hpi_pos])
                    hpi_pos.le (mul_nonneg (mul_nonneg (mul_nonneg hC_mn.le (abs_nonneg _)) hSp_pos.le) hUh_pos.le)
              _ = C_mn * |HeckeReciprocalBound.bound 2| * U_half * S_pow * (2 * Real.pi) := by ring
          refine hb_pol.trans ?_
          have hsum_3' :
              C_m2 * (1 + |s|) ^ 2 * (X'') ^ (a + 6 * D_dual.e - 1 / 2) * K_act * Real.pi +
                2 * (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect) * |2 - a - 6 * D_dual.e| +
                (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * HeckeReciprocalBound.bound 2) / (1 + T_dual) ^ n_rect * Real.pi ≤
              (C_m2 * (C_S_cond + 1) + 4 * C_mn * (C_S_cond + 1) + C_mn * |HeckeReciprocalBound.bound 2|) *
                U_half * S_pow * (2 * Real.pi) :=
            (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)
          calc (1 / (2 * Real.pi)) *
                (C_m2 * (1 + |s|) ^ 2 * (X'') ^ (a + 6 * D_dual.e - 1 / 2) * K_act * Real.pi +
                  2 * (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * K_act / (1 + T_dual) ^ n_rect) * |2 - a - 6 * D_dual.e| +
                  (C_mn * S_pow * (X'') ^ (3 / 2 : ℝ) * HeckeReciprocalBound.bound 2) / (1 + T_dual) ^ n_rect * Real.pi)
              ≤ (1 / (2 * Real.pi)) *
                  ((C_m2 * (C_S_cond + 1) + 4 * C_mn * (C_S_cond + 1) + C_mn * |HeckeReciprocalBound.bound 2|) *
                    U_half * S_pow * (2 * Real.pi)) :=
                mul_le_mul_of_nonneg_left hsum_3' (by positivity)
            _ = (C_m2 * (C_S_cond + 1) + 4 * C_mn * (C_S_cond + 1) + C_mn * |HeckeReciprocalBound.bound 2|) *
                  U_half * S_pow := by field_simp [hpi_pos.ne']
            _ ≤ M_coef * U_half * S_pow := by
                have hM_le : C_m2 * (C_S_cond + 1) + 4 * C_mn * (C_S_cond + 1) +
                    C_mn * |HeckeReciprocalBound.bound 2| ≤ M_coef := by
                  dsimp only [M_coef]; linarith only []
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hM_le hUh_pos.le) hSp_pos.le
        have hsq_norm := pow_le_pow_left₀ (norm_nonneg _) hnorm_1 2
        refine hsq_norm.trans ?_
        have hMc_le : M_coef ^ 2 ≤ C_pol_1 := by
          have hnn : 0 ≤ bf * (B_w * 49 * (1 + bf) ^ 2) ^ 2 := mul_nonneg hbf_pos.le (sq_nonneg _)
          dsimp only [C_pol_1]; linarith only [hnn]
        have hU_sq : (U ^ (((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t) / 2)) ^ 2 ≤
            U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hU_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hU1.le (by ring_nf; norm_num)
        have hS_sq : ((1 + |s|) ^ J_c3) ^ 2 = (1 + |s|) ^ (2 * J_c3) := by rw [← pow_mul, mul_comm]
        calc (M_coef * U ^ (((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t) / 2) * (1 + |s|) ^ J_c3) ^ 2
            = M_coef ^ 2 * (U ^ (((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t) / 2)) ^ 2 *
                ((1 + |s|) ^ J_c3) ^ 2 := by ring
          _ ≤ C_pol_1 * U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) *
                (1 + |s|) ^ (2 * J_c3) := by
              rw [hS_sq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hMc_le hU_sq (sq_nonneg _) hCpol1_pos.le) (by positivity)
  calc ‖HeckeDyadic.polynomial (targetRow η_base u) true (childLogTest wFresh s) X' 0 0‖ ^ 2
      ≤ (D_excl.card : ℝ) * ∑ _j_ex ∈ D_excl,
          C_pol_1 * U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) *
            (1 + |s|) ^ (2 * J_c3) :=
        hdecomp.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj_bound) (Nat.cast_nonneg _))
    _ = (D_excl.card : ℝ) ^ 2 * C_pol_1 *
          U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) *
          (1 + |s|) ^ (2 * J_c3) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_excl]; linarith only []) hCpol1_pos.le)
            (Real.rpow_nonneg hU_pos.le _))
          (by positivity)

/-! ### Part III: Stage-step Case 2, Case 3, and master sixth-power-free factored `L²` bound -/

/-- **Stage-step Case 2 buffered-bin bound (`2*a - 1 ≤ S.nu_lo` or `θ * S.jCap r ≤ z_J + z_coll`):**
Dispatches kept slots `T_keep ⊆ T'` on `U_H := U ^ H_free` either to the inner-stage
`EnvDeletedSourceEnergy` certificate (when `S.is_higher = true`, `4/5 ≤ H_free`, and
`r_act / H_free ∈ [S.r_prev_lo, 457/625]`) via `StageStepValid.case2_prev_keep_bound`, or to
Stage-0 `deleted_source_energy` via `StageStepValid.case2_stage0_keep_bound`. -/
theorem dual_case2_bin_bound_step
    (S : StageStepSpec) (hS : StageStepValid S)
    {Δ Δ_dual : ℝ} (D : Parameters.HighData Δ) (D_dual : Parameters.HighData Δ_dual)
    (emb : Fin D.N ↪ Fin D_dual.N)
    (hemb : ∀ j, D_dual.ell (emb j) = (2 / 3 : ℝ) * D.ell j)
    (F_dual : ProbeFinalAssembly.SourceData D_dual)
    {m_prev : ℝ} (hm_prev : 1 ≤ m_prev)
    (wFresh : 𝓢(ℝ, ℂ)) {af bf B_w : ℝ} (haf : 0 < af) (habf : af ≤ bf) (hBw0 : 0 ≤ B_w)
    (hs_w : Function.support (wFresh : ℝ → ℂ) ⊆ Set.Icc af bf) (hBw : ∀ y, ‖wFresh y‖ ≤ B_w)
    {τ_prev : ℝ} (deg_p : ℕ) (hτ_prev_pos : 0 < τ_prev)
    (hdel_p : ∀ data : RowData, ∃ C_p U_p : ℝ, 0 < C_p ∧ 1 < U_p ∧
      (S.is_higher = true →
        ∀ U : ℝ, U_p ≤ U →
        ∀ {d_inner r_orig_in : ℝ},
          S.d_prev_lo ≤ d_inner → d_inner ≤ 5 / 6 →
          S.r_prev_lo ≤ r_orig_in → r_orig_in ≤ 457 / 625 →
        ∀ (selected : Finset (Fin D.N)),
          (∑ j ∈ selected, D.ell j / d_inner) ≤ S.envPrev r_orig_in →
        let ell_sel : ↥selected → ℝ := fun s => D.ell s.val / d_inner
        let Z_dual : ℝ := U ^ (3 / (2 * d_inner))
        (((Finset.univ : Finset ↥selected) : Set ↥selected).PairwiseDisjoint
          (fun s : ↥selected =>
            InverseInitialPhysicalSlots.livePrimes F_dual.modulus ⊤ F_dual.W 2 (U ^ (ell_sel s)))) →
        (∀ j ∈ selected, ((deletedBase data).modulus.absNorm : ℝ) < U ^ (D.ell j / d_inner)) →
        ∀ (ζ_base : ℂ), ζ_base.re = 17 / 50 → |ζ_base.im| ≤ (1 / 2 : ℝ) * Z_dual ^ τ_prev →
        ∀ j_div ∈ idealDivisors (∏ P ∈ excluded data, P),
        ∀ rows : Finset O, (∀ u ∈ rows, ‖ringComplex u‖ ^ 2 ≤ U) →
        ∀ θ : ℝ,
          (∑ u ∈ rows, ‖deletedSelectedSource data F_dual.modulus ⊤
            (childLogTest (fun x => star (wFresh x)) θ)
            (fun _ => F_dual.W) U (shiftedExponent data U r_orig_in j_div) 0 0 bf
            (fun _ => 2) ell_sel (fun _ => ζ_base) u‖ ^ 2) ≤
            C_p * U ^ (1 + m_prev * D_dual.t) * ((1 + ‖θ‖) ^ deg_p) ^ 2))
    {τ_dual : ℝ} (hτ_pos : 0 < τ_dual) (hτ_le : 2 * τ_dual ≤ D_dual.t)
    (hτ_prev_le : 2 * τ_dual ≤ τ_prev)
    (n_bins : ℕ) :
    ∃ J_c2 : ℕ, ∀ data : RowData, ∃ C_c2 U_c2 : ℝ, 0 < C_c2 ∧ 1 < U_c2 ∧
      ∀ U : ℝ, U_c2 ≤ U →
      ∀ {d_outer r θ ell z_Jv x6 V₀ z_J z_coll X' : ℝ},
        S.d_lo ≤ d_outer → d_outer ≤ 5 / 6 →
        S.r_lo ≤ r → r ≤ S.r_top →
        0 ≤ θ → θ ≤ 1 →
        0 ≤ ell → ell ≤ 1 / 125 →
        0 ≤ z_Jv → z_Jv ≤ ell →
        0 ≤ x6 → 0 ≤ V₀ → 0 ≤ z_J → 0 ≤ z_coll →
      let u_sel := θ * S.width r
      let H_th := (1 - θ) * 1 + θ * S.dualScale r
      let z_rem_th := (1 - θ) * S.prevLine r + θ * S.remWidth r
      let H_free := H_th - 6 * ell - 6 * x6
      let r_unm := r - V₀ - 3 * ell + z_Jv - z_coll
      let z_T_cap := z_rem_th - z_Jv - z_J - z_coll
      max (1 / 10) (r_unm + 10 * D_dual.t) < H_free → H_free ≤ 1 →
      0 < X' → X' ≤ U ^ r_unm →
      ∀ (T' : Finset (Fin D.N)), (∑ j ∈ T', D.ell j / d_outer) ≤ z_T_cap →
      let Z_dual := U ^ (3 / (2 * d_outer))
      ∀ {i_bin : ℕ} {a : ℝ}, 1 ≤ i_bin → i_bin ≤ n_bins → 51 / 100 ≤ a → a ≤ 1 →
        (2 * a - 1 ≤ S.nu_lo ∨ (2 * a - 1 ≤ 3 / 4 ∧ θ * S.jCap r ≤ z_J + z_coll)) →
      ∀ (rows_bin : Finset FreeRow),
        (∀ u ∈ rows_bin, Z_dual ^ (1 / 100 : ℝ) ≤ rowNorm u ∧ rowNorm u ≤ U ^ H_free) →
        (∀ u ∈ rows_bin, detectorMaximum
          (sourceDetectorFamily F_dual.S F_dual.exclusions.prime (deletedBase data).inverse u
            (rayCubeFamily F_dual.modulus ⊤ le_top u))
          (3 * (i_bin + 1 : ℕ) * Z_dual ^ τ_dual) < a + 2 * D_dual.e) →
      ∀ (ζ : ℂ), ζ.re = 17 / 50 → |ζ.im| ≤ Z_dual ^ τ_dual →
      ∀ s : ℝ,
        (∑ u ∈ rows_bin,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
              (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
          C_c2 * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
            (1 + |s|) ^ (2 * J_c2) := by
  have hbf_pos : 0 < bf := haf.trans_le habf
  let wConj : ℝ → ℂ := fun x => star (wFresh x)
  have hsm_conj : ContDiff ℝ ∞ wConj :=
    Complex.conjCLE.contDiff.comp (wFresh.smooth ⊤)
  have hs_conj : Function.support wConj ⊆ Set.Icc af bf := by
    intro x hx; rw [Function.mem_support] at hx; exact hs_w (star_ne_zero.mp hx)
  obtain ⟨w_one, a_one, b_one, ha_one, hab_one, _, hs_one, hsm_one, hpol_one⟩ :=
    exists_unit_polynomial_window F_dual
  obtain ⟨deg₁, hdel₁⟩ := deleted_source_energy F_dual wConj af bf haf habf hs_conj hsm_conj
    D_dual.t D_dual.t_pos D.N
  obtain ⟨deg₀, hdel₀⟩ := deleted_source_energy F_dual w_one a_one b_one ha_one hab_one
    hs_one hsm_one D_dual.t D_dual.t_pos D.N
  have hray_all := dual_ray_prime_bin_supply_wide D D_dual emb hemb F_dual hτ_pos hτ_le n_bins
  obtain ⟨U_disj, _hU_disj1, hdisj_all⟩ := dual_livePrimes_disjoint_eventually_wide D D_dual F_dual
  have hU_τ_ev : ∀ᶠ U : ℝ in atTop, 2 ≤ U ^ (τ_prev / 2) :=
    (tendsto_rpow_atTop (half_pos hτ_prev_pos)).eventually (eventually_ge_atTop 2)
  obtain ⟨U_τ2, hU_τ2⟩ := eventually_atTop.mp hU_τ_ev
  let J_c2 : ℕ := max deg_p (max deg₁ deg₀)
  refine ⟨J_c2, ?_⟩
  intro data
  obtain ⟨C_p, U_p, hC_p, hU_p, hm_p⟩ := hdel_p data
  obtain ⟨C₁, U₁, hC₁, hU₁, hm₁⟩ := hdel₁ data
  obtain ⟨C₀, U₀, hC₀, _hU₀, hm₀⟩ := hdel₀ data
  obtain ⟨U_ray, hU_ray1, hray⟩ := hray_all data
  have hell_min_pos : ∀ j : Fin D.N, 0 < D.ell j / (5 / 6 : ℝ) :=
    fun j => div_pos (D.slots_bounds j).1 (by norm_num)
  have hmod_ev : ∀ᶠ U : ℝ in atTop, ∀ j : Fin D.N,
      ((deletedBase data).modulus.absNorm : ℝ) < U ^ (D.ell j / (5 / 6 : ℝ)) := by
    rw [Filter.eventually_all]
    intro j
    exact (tendsto_rpow_atTop (hell_min_pos j)).eventually (eventually_gt_atTop _)
  obtain ⟨U_mod, hU_mod⟩ := eventually_atTop.mp hmod_ev
  let U_max_in : ℝ := max U_p (max U₁ U₀)
  let U_c2 : ℝ := max (max U_ray U_disj) (max (max U_mod U_τ2) (U_max_in ^ (10 : ℝ)))
  have hU_c2_1 : 1 < U_c2 := lt_of_lt_of_le hU_ray1 ((le_max_left _ _).trans (le_max_left _ _))
  let C_unit : ℝ := bf * (B_w * 49 * (1 + bf) ^ 2) ^ 2 + 1
  have hCunit_pos : 0 < C_unit := by
    have : 0 ≤ bf * (B_w * 49 * (1 + bf) ^ 2) ^ 2 := mul_nonneg hbf_pos.le (sq_nonneg _)
    dsimp only [C_unit]; linarith
  let C_c2 : ℝ := C_unit * (C_p + C₁ + C₀ + 1)
  have hCc2_pos : 0 < C_c2 := mul_pos hCunit_pos (by linarith [hC_p, hC₁, hC₀])
  refine ⟨C_c2, U_c2, hCc2_pos, hU_c2_1, ?_⟩
  intro U hU d_outer r θ ell z_Jv x6 V₀ z_J z_coll X'
    hd_lo_S hd_hi hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ0 hzc0
    u_sel H_th z_rem_th H_free r_unm z_T_cap hHf_gt hHf_hi hX' hX'_le
    T' hzT_le Z_dual i_bin a hi_lo hi_hi ha_lo ha_hi hcase rows_bin hrows_norm hnext
    ζ hζ_re hζ_im s
  have hd_lo : 8 / 25 ≤ d_outer := hS.d_lo_bounds.1.trans hd_lo_S
  have hU1 : 1 < U := hU_c2_1.trans_le hU
  have hU_pos : 0 < U := zero_lt_one.trans hU1
  have hd_pos : 0 < d_outer := by linarith only [hd_lo]
  have hHf_lo10 : 1 / 10 < H_free := (le_max_left _ _).trans_lt hHf_gt
  have hHf_lo5 : 5 / 100 ≤ H_free := by linarith only [hHf_lo10]
  have hHf_pos : 0 < H_free := by linarith only [hHf_lo10]
  have ht0 := D_dual.t_pos
  have ht_small := D_dual.t_small
  have hchild_supp : ∀ y, childLogTest wFresh s y ≠ 0 → y ≤ bf :=
    fun y hy => (hs_w (fun hz => hy (by simp only [childLogTest, hz, zero_mul]))).2
  have hchild_norm : ∀ y, ‖childLogTest wFresh s y‖ ≤ B_w := by
    intro y; unfold childLogTest; rw [norm_mul, kernelLogPhase_norm, mul_one]; exact hBw y
  by_cases hlt_bf : bf * X' < 1
  · have hsum0 : (∑ u ∈ rows_bin,
        ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
            (childLogTest wFresh s) X' 0 0 *
          ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      rw [polynomial_eq_zero_of_mul_lt_one _ _ hX' hchild_supp hlt_bf, zero_mul, norm_zero, sq, zero_mul]
    rw [hsum0]
    exact mul_nonneg (mul_nonneg hCc2_pos.le (Real.rpow_nonneg hU_pos.le _)) (by positivity)
  · let w_slot : Fin D.N → ℝ := fun j => D.ell j / d_outer
    have hw_nn : ∀ j ∈ T', 0 ≤ w_slot j :=
      fun j _ => div_nonneg (D.slots_bounds j).1.le hd_pos.le
    have hw_mesh : ∀ j ∈ T', w_slot j ≤ D_dual.t := by
      intro j _; dsimp only [w_slot]; rw [div_le_iff₀ hd_pos]
      have hb_emb := (D_dual.slots_bounds (emb j)).2.2
      have hemb_j := hemb j
      have hb_dual : D.ell j ≤ (3 / 400) * D_dual.t := by linarith only [hb_emb, hemb_j]
      nlinarith only [hb_dual, hd_lo, ht0]
    let z_T_act : ℝ := ∑ j ∈ T', w_slot j
    have hzT_act0 : 0 ≤ z_T_act := Finset.sum_nonneg hw_nn
    let r_pos : ℝ := max 0 r_unm
    have hrpos_lt : r_pos + 10 * D_dual.t < H_free := by
      dsimp only [r_pos]
      rcases le_total 0 r_unm with h0 | h0
      · rw [max_eq_right h0]; exact (le_max_right _ _).trans_lt hHf_gt
      · rw [max_eq_left h0]; linarith only [hHf_lo10, ht_small]
    let U_H : ℝ := U ^ H_free
    have hUH_gt1 : 1 < U_H := Real.one_lt_rpow hU1 hHf_pos
    have hUH_pos : 0 < U_H := zero_lt_one.trans hUH_gt1
    have hUH_ge : U_max_in ≤ U_H := by
      have h1 : U_max_in ^ (10 : ℝ) ≤ U :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hU
      have hpos_m : 0 < U_max_in :=
        zero_lt_one.trans (lt_of_lt_of_le hU_p (le_max_left _ _))
      have h2 : U_max_in ≤ U ^ (1 / 10 : ℝ) := by
        calc U_max_in = (U_max_in ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
              rw [← Real.rpow_mul hpos_m.le]; norm_num
          _ ≤ U ^ (1 / 10 : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hpos_m.le _) h1 (by norm_num)
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le hU1.le hHf_lo10.le)
    have hUH_1_le_m : U_H ^ (1 + D_dual.t) ≤ U_H ^ (1 + m_prev * D_dual.t) :=
      Real.rpow_le_rpow_of_exponent_le hUH_gt1.le (by nlinarith only [hm_prev, ht0])
    have h1_mem_div : (1 : Ideal O) ∈ idealDivisors (∏ P ∈ excluded data, P) := by
      have hsq := InverseInitialExcludedPolynomial.prime_product_squarefree (excluded data)
        (reflectionExcludedPrimes_prime (basePeriod data))
      exact (mem_idealDivisors hsq.ne_zero).mpr (one_dvd _)
    have hshift1 (r_H : ℝ) : shiftedExponent data U_H r_H 1 = r_H := by
      unfold shiftedExponent
      rw [map_one Ideal.absNorm, Nat.cast_one, Real.logb_one, sub_zero]
    let rows_O : Finset O := rows_bin.image Subtype.val
    have hrows_O_norm : ∀ x ∈ rows_O, ‖ringComplex x‖ ^ 2 ≤ U_H := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      rw [ringComplex_norm_sq_eq_absNorm_span]; exact (hrows_norm u hu).2
    have habs0 := abs_nonneg s
    have h1s_degp : ((1 + ‖-s‖) ^ deg_p) ^ 2 ≤ (1 + |s|) ^ (2 * J_c2) := by
      rw [norm_neg, Real.norm_eq_abs, ← pow_mul]
      exact pow_le_pow_right₀ (by linarith only [habs0]) (by dsimp only [J_c2]; omega)
    have h1s_deg₁ : ((1 + ‖-s‖) ^ deg₁) ^ 2 ≤ (1 + |s|) ^ (2 * J_c2) := by
      rw [norm_neg, Real.norm_eq_abs, ← pow_mul]
      exact pow_le_pow_right₀ (by linarith only [habs0]) (by dsimp only [J_c2]; omega)
    have h1s_deg₀ : ((1 + ‖(0 : ℝ)‖) ^ deg₀) ^ 2 ≤ (1 + |s|) ^ (2 * J_c2) := by
      simp only [norm_zero, add_zero, one_pow]
      exact one_le_pow₀ (by linarith only [habs0])
    have hCu1 : 1 ≤ C_unit := by
      have hnn : 0 ≤ bf * (B_w * 49 * (1 + bf) ^ 2) ^ 2 := mul_nonneg hbf_pos.le (sq_nonneg _)
      dsimp only [C_unit]; linarith only [hnn]
    let δ_drop : ℝ := z_T_cap - z_T_act
    have hδ_drop0 : 0 ≤ δ_drop := sub_nonneg.mpr hzT_le
    let z_J' : ℝ := z_J + δ_drop
    have hzJ'0 : 0 ≤ z_J' := add_nonneg hzJ0 hδ_drop0
    have hcase' : 2 * a - 1 ≤ S.nu_lo ∨
        (2 * a - 1 ≤ 3 / 4 ∧ θ * S.jCap r ≤ z_J' + z_coll) :=
      hcase.imp id (fun ⟨h1, h2⟩ => ⟨h1, by dsimp only [z_J']; linarith only [h2, hδ_drop0]⟩)
    have hzT'_eq : z_rem_th - z_Jv - z_J' - z_coll = z_T_act := by
      dsimp only [z_J', δ_drop, z_T_cap]; ring
    have hν0 : 0 ≤ 2 * a - 1 := by linarith only [ha_lo]
    have hν1 : 2 * a - 1 ≤ 1 := by linarith only [ha_hi]
    have hor_eq : orientedProfile true (childLogTest wFresh s) = childLogTest wConj (-s) := by
      funext x; unfold orientedProfile childLogTest kernelLogPhase
      rw [if_pos rfl]; dsimp only [wConj]; rw [map_mul]; congr 1
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    -- Greedy subset helper for any positive cap `3 * D_dual.t < b_cap`.
    have pick_keep : ∀ b_cap : ℝ, 3 * D_dual.t < b_cap →
        ∃ T_keep ⊆ T',
          min z_T_act b_cap - 2 * D_dual.t ≤ ∑ j ∈ T_keep, w_slot j ∧
            ∑ j ∈ T_keep, w_slot j < b_cap := by
      intro b_cap hb_gt
      by_cases hsmall_cap : min z_T_act b_cap ≤ 2 * D_dual.t
      · exact ⟨∅, Finset.empty_subset _, by simp only [Finset.sum_empty]; linarith only [hsmall_cap],
          by simp only [Finset.sum_empty]; linarith only [hb_gt, ht0]⟩
      · have hgt : 2 * D_dual.t < min z_T_act b_cap := not_le.mp hsmall_cap
        have hcap_le_zT : min z_T_act b_cap ≤ z_T_act := min_le_left _ _
        obtain ⟨T_keep, hsub, hlo, hhi⟩ := exists_subset_sum_interval
          (mesh := D_dual.t) (target := min z_T_act b_cap - 2 * D_dual.t) T' w_slot ht0.le
          hw_nn hw_mesh (by linarith only [hgt]) (by linarith only [hcap_le_zT, ht0])
        have hcb : min z_T_act b_cap ≤ b_cap := min_le_right _ _
        exact ⟨T_keep, hsub, hlo, by linarith only [hhi, hcb, ht0]⟩
    -- Shared assembly combining a `T_keep ⊆ T'` kept-sum bound with dropped-slot `ray_prime_bin_bound`.
    have combine_keep : ∀ (T_keep : Finset (Fin D.N)), T_keep ⊆ T' →
        (∑ u ∈ rows_bin,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
              (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2) ≤
          C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2) →
        3 * ell + 5 * u_sel + x6 + H_free +
          (2 * a - 1) * (z_T_act - ∑ j ∈ T_keep, w_slot j) ≤
          1 + (2 * a - 1) * (2 * D_dual.t) →
        (∑ u ∈ rows_bin,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
              (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2) ≤
          C_c2 * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
            (1 + |s|) ^ (2 * J_c2) := by
      intro T_keep hTk_sub hkept_sum hexp_keep
      let z_keep : ℝ := ∑ j ∈ T_keep, w_slot j
      have hz_keep0 : 0 ≤ z_keep := Finset.sum_nonneg (fun j hj => hw_nn j (hTk_sub hj))
      have hray_u : ∀ u ∈ rows_bin,
          ‖∏ j ∈ T' \ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2 ≤
          U ^ (((2 * a - 1) + 2 * D_dual.t) * (z_T_act - z_keep)) := by
        intro u hu
        rw [norm_prod, ← Finset.prod_pow]
        have h1 : ∀ j ∈ T' \ T_keep,
            ‖HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2 ≤
            U ^ (((2 * a - 1) + 2 * D_dual.t) * w_slot j) := by
          intro j _
          have hrj := hray U (((le_max_left _ _).trans (le_max_left _ _)).trans hU)
            hd_lo hd_hi hHf_lo5 hHf_hi hi_lo hi_hi ha_lo ha_hi
            u (hrows_norm u hu).1 (hrows_norm u hu).2 (hnext u hu) ζ hζ_re hζ_im j
          refine (pow_le_pow_left₀ (norm_nonneg _) hrj 2).trans_eq ?_
          dsimp only [w_slot]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.rpow_nonneg hU_pos.le _),
            ← Real.rpow_mul hU_pos.le]
          congr 1; ring
        have hsdiff_sum : (∑ j ∈ T' \ T_keep, w_slot j) = z_T_act - z_keep := by
          have hs := Finset.sum_sdiff (f := w_slot) hTk_sub
          dsimp only [z_T_act, z_keep]; linarith only [hs]
        calc (∏ j ∈ T' \ T_keep, ‖HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2)
            ≤ ∏ j ∈ T' \ T_keep, U ^ (((2 * a - 1) + 2 * D_dual.t) * w_slot j) :=
              Finset.prod_le_prod (fun _ _ => sq_nonneg _) h1
          _ = U ^ (∑ j ∈ T' \ T_keep, ((2 * a - 1) + 2 * D_dual.t) * w_slot j) :=
              (Real.rpow_sum_of_pos hU_pos _ _).symm
          _ = _ := by rw [← Finset.mul_sum, hsdiff_sum]
      have hdrop_le1 : z_T_act - z_keep ≤ 1 := by
        have h1 : z_T_act ≤ (1 / 6 : ℝ) / d_outer := by
          dsimp only [z_T_act, w_slot]; rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right
            ((Finset.sum_le_univ_sum_of_nonneg (fun j => (D.slots_bounds j).1.le)).trans_eq D.slots_sum)
            hd_pos.le
        have h2 : (1 / 6 : ℝ) / d_outer ≤ 1 := (div_le_iff₀ hd_pos).mpr (by linarith only [hd_lo])
        linarith only [h1, h2, hz_keep0]
      have hexp_tot : H_free * (1 + m_prev * D_dual.t) +
          ((2 * a - 1) + 2 * D_dual.t) * (z_T_act - z_keep) ≤
          1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t := by
        have hm0 : 0 ≤ m_prev * D_dual.t := mul_nonneg (by linarith only [hm_prev]) ht0.le
        have h1 : H_free * (m_prev * D_dual.t) ≤ m_prev * D_dual.t := mul_le_of_le_one_left hm0 hHf_hi
        have h2 : 2 * D_dual.t * (z_T_act - z_keep) ≤ 2 * D_dual.t :=
          mul_le_of_le_one_right (by linarith only [ht0]) hdrop_le1
        have h3 : (2 * a - 1) * (2 * D_dual.t) ≤ 2 * D_dual.t :=
          mul_le_of_le_one_left (by linarith only [ht0]) hν1
        have hlin1 : H_free * (1 + m_prev * D_dual.t) = H_free + H_free * (m_prev * D_dual.t) := by ring
        have hlin2 : ((2 * a - 1) + 2 * D_dual.t) * (z_T_act - z_keep) =
            (2 * a - 1) * (z_T_act - z_keep) + 2 * D_dual.t * (z_T_act - z_keep) := by ring
        dsimp only [z_keep] at h2 hlin2 ⊢
        linarith only [hexp_keep, h1, h2, h3, hlin1, hlin2, ht0]
      have hprod_split : ∀ u : FreeRow,
          (∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (w_slot j)) ζ) =
          (∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (w_slot j)) ζ) *
          (∏ j ∈ T' \ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (w_slot j)) ζ) :=
        fun _ => by rw [mul_comm, Finset.prod_sdiff hTk_sub]
      calc (∑ u ∈ rows_bin,
            ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                (childLogTest wFresh s) X' 0 0 *
              ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2)
          ≤ ∑ u ∈ rows_bin,
              ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                  (childLogTest wFresh s) X' 0 0 *
                ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                  F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2 *
              U ^ (((2 * a - 1) + 2 * D_dual.t) * (z_T_act - z_keep)) := by
            apply Finset.sum_le_sum; intro u hu
            rw [hprod_split u, ← mul_assoc, norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_left (hray_u u hu) (sq_nonneg _)
        _ = (∑ u ∈ rows_bin,
              ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                  (childLogTest wFresh s) X' 0 0 *
                ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                  F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2) *
            U ^ (((2 * a - 1) + 2 * D_dual.t) * (z_T_act - z_keep)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2)) *
              U ^ (((2 * a - 1) + 2 * D_dual.t) * (z_T_act - z_keep)) :=
            mul_le_mul_of_nonneg_right hkept_sum (Real.rpow_nonneg hU_pos.le _)
        _ = C_c2 * (U ^ (H_free * (1 + m_prev * D_dual.t)) *
              U ^ (((2 * a - 1) + 2 * D_dual.t) * (z_T_act - z_keep))) *
            (1 + |s|) ^ (2 * J_c2) := by
            dsimp only [U_H]; rw [← Real.rpow_mul hU_pos.le]; ring
        _ ≤ _ := by
            rw [← Real.rpow_add hU_pos]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_tot) hCc2_pos.le)
              (by positivity)
    -- Helper proving disjointness and modulus largeness for any `T_keep ⊆ T'` at `(U_H, ell_H)`.
    have slot_gates : ∀ (T_keep : Finset (Fin D.N)),
        let ell_H : ↥T_keep → ℝ := fun j => w_slot j.val / H_free
        (∀ j : ↥T_keep, U_H ^ (ell_H j) = U ^ (w_slot j.val)) ∧
        (((Finset.univ : Finset ↥T_keep) : Set ↥T_keep).PairwiseDisjoint
          (fun j => InverseInitialPhysicalSlots.livePrimes F_dual.modulus ⊤ F_dual.W 2 (U_H ^ (ell_H j)))) ∧
        (∀ j ∈ T_keep, ((deletedBase data).modulus.absNorm : ℝ) < U ^ (w_slot j)) := by
      intro T_keep ell_H
      have hUH_ell : ∀ j : ↥T_keep, U_H ^ (ell_H j) = U ^ (w_slot j.val) := by
        intro j; dsimp only [U_H, ell_H]; rw [← Real.rpow_mul hU_pos.le, mul_div_cancel₀ _ hHf_pos.ne']
      refine ⟨hUH_ell, ?_, ?_⟩
      · intro j₁ _ j₂ _ hne
        simp only [hUH_ell]
        exact hdisj_all U (((le_max_right _ _).trans (le_max_left _ _)).trans hU) hd_lo hd_hi
          (Finset.mem_univ j₁.val) (Finset.mem_univ j₂.val) (fun hv => hne (Subtype.ext hv))
      · intro j _
        have hm := hU_mod U (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hU) j
        have hexp : D.ell j / (5 / 6 : ℝ) ≤ w_slot j :=
          div_le_div_of_nonneg_left (D.slots_bounds j).1.le hd_pos hd_hi
        exact hm.trans_le (Real.rpow_le_rpow_of_exponent_le hU1.le hexp)
    -- Dispatch across `X' < 1`, inner-stage `EnvDeletedSourceEnergy`, and Stage-0 `deleted_source_energy`.
    by_cases hX1 : X' < 1
    · -- Subbranch 1 (`1 / bf ≤ X' < 1`): Stage-0 `w_one` at `r_eff = 0`.
      have hbfX : 1 ≤ bf * X' := not_lt.mp hlt_bf
      let b0_zero : ℝ := min ((H_free - 0) / 2) ((3 * H_free - 2 * 0) / 8)
      have hb0_gt : 3 * D_dual.t < b0_zero := by
        dsimp only [b0_zero]; apply lt_min <;> linarith only [hHf_lo10, ht_small]
      obtain ⟨T_keep, hTk_sub, hTk_lo, hTk_lt⟩ := pick_keep b0_zero hb0_gt
      let ell_H : ↥T_keep → ℝ := fun j => w_slot j.val / H_free
      obtain ⟨hUH_ell, hdisj_keep, hlarge_U⟩ := slot_gates T_keep
      have hlarge_keep : ∀ j : ↥T_keep, ((deletedBase data).modulus.absNorm : ℝ) < U_H ^ (ell_H j) :=
        fun j => (hUH_ell j).symm ▸ hlarge_U j.val j.property
      have hell_H0 : ∀ j : ↥T_keep, 0 ≤ ell_H j :=
        fun j => div_nonneg (hw_nn j.val (hTk_sub j.property)) hHf_pos.le
      have hsum_ell_H : (∑ j : ↥T_keep, ell_H j) = (∑ j ∈ T_keep, w_slot j) / H_free := by
        dsimp only [ell_H]; rw [← Finset.sum_div]
        exact congrArg (fun x => x / H_free) (Finset.sum_coe_sort T_keep w_slot)
      have hcard_Tk : Fintype.card ↥T_keep ≤ D.N := by
        rw [Fintype.card_coe]; exact (Finset.card_le_univ T_keep).trans_eq (Fintype.card_fin D.N)
      have hcap1_0 : (0 : ℝ) + 2 * (∑ j : ↥T_keep, ell_H j) < 1 := by
        rw [zero_add, hsum_ell_H, mul_div_assoc', div_lt_one hHf_pos]
        have hlt1 : ∑ j ∈ T_keep, w_slot j < (H_free - 0) / 2 := hTk_lt.trans_le (min_le_left _ _)
        linarith only [hlt1]
      have hcap2_0 : 2 * (0 : ℝ) + 8 * (∑ j : ↥T_keep, ell_H j) < 3 := by
        rw [mul_zero, zero_add, hsum_ell_H, mul_div_assoc', div_lt_iff₀ hHf_pos]
        have hlt2 : ∑ j ∈ T_keep, w_slot j < (3 * H_free - 2 * 0) / 8 := hTk_lt.trans_le (min_le_right _ _)
        linarith only [hlt2]
      have hdel_val :
          (∑ x ∈ rows_O,
            ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest w_one 0) (fun _ => F_dual.W)
              U_H 0 0 0 b_one (fun _ => 2) ell_H (fun _ => ζ) x‖ ^ 2) ≤
          C₀ * U_H ^ (1 + D_dual.t) * ((1 + ‖(0 : ℝ)‖) ^ deg₀) ^ 2 := by
        simpa only [hshift1 0] using hm₀ U_H (((le_max_right U₁ U₀).trans (le_max_right _ _)).trans hUH_ge)
          hcard_Tk F_dual.modulus ⊤ ell_H (fun _ => ζ) hell_H0 (fun _ => by rw [hζ_re]; norm_num)
          hdisj_keep hlarge_keep 0 le_rfl hcap1_0 hcap2_0 1 h1_mem_div rows_O hrows_O_norm 0
      have hpol_u : ∀ u ∈ rows_bin,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
            (childLogTest wFresh s) X' 0 0‖ ^ 2 ≤ C_unit := by
        intro u _
        have hb1 := polynomial_unit_scale_norm_sq_le (targetRow (deletedBase data).inverse u)
          (childLogTest wFresh s) hX' hbf_pos.le hBw0 hchild_supp hchild_norm hbfX hX1.le
        dsimp only [C_unit]; linarith only [hb1]
      have hnorm_id : ∀ u ∈ rows_bin,
          ‖∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (w_slot j)) ζ‖ =
          ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest w_one 0) (fun _ => F_dual.W)
            U_H 0 0 0 b_one (fun _ => 2) ell_H (fun _ => ζ) u.val‖ := by
        intro u _
        have hpol1 : HeckeDyadic.polynomial ((data.character ⟨u.val, u.property.1⟩).excludePrimes
            (excluded data) (reflectionExcludedPrimes_prime (basePeriod data)))
            true (childLogTest w_one 0) (U_H ^ (0 : ℝ)) 0 0 = 1 := by
          rw [Real.rpow_zero]; exact hpol_one _
        have hd_init := deleted_physical_slots_norm_initial data ⟨u.val, u.property.1⟩
          F_dual.modulus ⊤ (childLogTest w_one 0) (fun _ : ↥T_keep => F_dual.W)
          U_H 0 0 0 b_one (fun _ => 1) (fun _ => 2) ell_H (fun _ => ζ) hUH_pos
          (fun y hy => (hs_one (fun hz => hy (by simp only [childLogTest, hz, zero_mul]))).2)
          (fun _ => F_dual.complex_support) (fun j => by rw [one_mul]; exact hlarge_keep j)
        rw [hpol1, one_mul] at hd_init
        have hprod_coe : (∏ j : ↥T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U_H ^ (ell_H j)) ζ) =
            ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (w_slot j)) ζ :=
          (Finset.prod_congr rfl (fun j _ => by dsimp only [ell_H]; rw [hUH_ell j])).trans
            (Finset.prod_coe_sort T_keep
              (fun j => HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val F_dual.W 2 (U ^ (w_slot j)) ζ))
        rwa [hprod_coe] at hd_init
      let f_src0 : O → ℝ := fun x =>
        ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest w_one 0) (fun _ => F_dual.W)
          U_H 0 0 0 b_one (fun _ => 2) ell_H (fun _ => ζ) x‖ ^ 2
      have hsum_img : (∑ u ∈ rows_bin, f_src0 u.val) = ∑ x ∈ rows_O, f_src0 x :=
        (Finset.sum_image (f := f_src0) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)).symm
      have hkept_0 :
          (∑ u ∈ rows_bin,
            ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                (childLogTest wFresh s) X' 0 0 *
              ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2) ≤
          C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2) := by
        have hC_le : C_unit * C₀ ≤ C_c2 := by
          dsimp only [C_c2]; nlinarith only [hC_p, hC₁, hC₀, hCunit_pos]
        calc (∑ u ∈ rows_bin,
              ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                  (childLogTest wFresh s) X' 0 0 *
                ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                  F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2)
            ≤ ∑ u ∈ rows_bin, C_unit * f_src0 u.val := by
              apply Finset.sum_le_sum; intro u hu
              rw [norm_mul, mul_pow, hnorm_id u hu]
              exact mul_le_mul_of_nonneg_right (hpol_u u hu) (sq_nonneg _)
          _ = C_unit * ∑ x ∈ rows_O, f_src0 x := by rw [← Finset.mul_sum, hsum_img]
          _ ≤ C_unit * (C₀ * U_H ^ (1 + D_dual.t) * ((1 + ‖(0 : ℝ)‖) ^ deg₀) ^ 2) :=
              mul_le_mul_of_nonneg_left hdel_val hCunit_pos.le
          _ = (C_unit * C₀) * U_H ^ (1 + D_dual.t) * ((1 + ‖(0 : ℝ)‖) ^ deg₀) ^ 2 := by ring
          _ ≤ C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2) :=
              mul_le_mul (mul_le_mul hC_le hUH_1_le_m (Real.rpow_nonneg hUH_pos.le _) hCc2_pos.le)
                h1s_deg₀ (sq_nonneg _) (mul_nonneg hCc2_pos.le (Real.rpow_nonneg hUH_pos.le _))
      have htrig_0 : S.is_higher = false ∨ H_free ≤ 4 / 5 ∨
          (S.is_higher = true ∧ (0 : ℝ) ≤ S.r_prev_lo * H_free) ∨
          (457 / 625) * H_free ≤ 0 := by
        cases hh : S.is_higher
        · exact Or.inl rfl
        · have hrp_lo := (hS.higher_d_step hh).2.2.1
          exact Or.inr (Or.inr (Or.inl ⟨rfl, mul_nonneg (by linarith only [hrp_lo]) hHf_pos.le⟩))
      have hexp_0 := hS.case2_stage0_keep_bound (H_free := H_free) (r_eff := 0)
        (z_keep := ∑ j ∈ T_keep, w_slot j) (mesh_err := 2 * D_dual.t)
        hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ'0 hzc0 hν0 hcase'
        rfl hHf_pos.le le_rfl hHf_pos.le (le_max_left 0 _) htrig_0
        (by rw [hzT'_eq]; exact hzT_act0)
        (by rw [hzT'_eq]; exact hTk_lo)
      rw [hzT'_eq] at hexp_0
      exact combine_keep T_keep hTk_sub hkept_0 hexp_0
    · -- Main case `1 ≤ X' ≤ U ^ r_unm`.
      have hX_ge1 : 1 ≤ X' := not_lt.mp hX1
      let r_act : ℝ := Real.logb U X'
      have hract0 : 0 ≤ r_act := Real.logb_nonneg hU1 hX_ge1
      have hract_pos : r_act ≤ r_pos :=
        ((Real.logb_le_iff_le_rpow hU1 hX').mpr hX'_le).trans (le_max_right 0 r_unm)
      have hract_lt : r_act + 10 * D_dual.t < H_free := by linarith only [hract_pos, hrpos_lt]
      let r_H : ℝ := r_act / H_free
      have hrH0 : 0 ≤ r_H := div_nonneg hract0 hHf_pos.le
      have hUH_r : U_H ^ r_H = X' := by
        dsimp only [U_H, r_H]
        rw [← Real.rpow_mul hU_pos.le, mul_div_cancel₀ _ hHf_pos.ne']
        exact Real.rpow_logb hU_pos hU1.ne' hX'
      by_cases h_inner : S.is_higher = true ∧ 4 / 5 ≤ H_free ∧
          S.r_prev_lo * H_free ≤ r_act ∧ r_act ≤ (457 / 625) * H_free
      · -- Subbranch 2a: Inner-stage `EnvDeletedSourceEnergy` at `d_inner := d_outer * H_free`.
        obtain ⟨hhigh, hHf_45, hr_in_lo, hr_in_hi⟩ := h_inner
        let b_prev : ℝ := S.g0_prev * H_free - S.g1_prev * r_act
        have hb_prev_gt : 3 * D_dual.t < b_prev := by
          have hg := hS.g_bounds
          have hg1_mul : S.g1_prev * r_act ≤ (3 / 5) * ((457 / 625) * H_free) := by
            calc S.g1_prev * r_act ≤ (3 / 5) * r_act := mul_le_mul_of_nonneg_right hg.2.2.2.1 hract0
              _ ≤ (3 / 5) * ((457 / 625) * H_free) := mul_le_mul_of_nonneg_left hr_in_hi (by norm_num)
          have hg0_mul : (1 / 2) * H_free ≤ S.g0_prev * H_free :=
            mul_le_mul_of_nonneg_right hg.1 hHf_pos.le
          dsimp only [b_prev]
          linarith only [hg0_mul, hg1_mul, hHf_45, ht_small]
        obtain ⟨T_keep, hTk_sub, hTk_lo, hTk_lt⟩ := pick_keep b_prev hb_prev_gt
        let d_inner : ℝ := d_outer * H_free
        have hd_step := hS.higher_d_step hhigh
        have hd_in_lo : S.d_prev_lo ≤ d_inner := by
          dsimp only [d_inner]
          calc S.d_prev_lo ≤ (4 / 5) * S.d_lo := hd_step.2.1
            _ ≤ H_free * d_outer := mul_le_mul hHf_45 hd_lo_S (by linarith only [hS.d_lo_bounds.1]) hHf_pos.le
            _ = d_outer * H_free := mul_comm _ _
        have hd_in_hi : d_inner ≤ 5 / 6 := by
          dsimp only [d_inner]; nlinarith only [hd_hi, hHf_hi, hd_pos, hHf_pos]
        have hrH_lo : S.r_prev_lo ≤ r_H := (le_div_iff₀ hHf_pos).mpr hr_in_lo
        have hrH_hi : r_H ≤ 457 / 625 := (div_le_iff₀ hHf_pos).mpr hr_in_hi
        have hw_div_eq : ∀ j : Fin D.N, D.ell j / d_inner = w_slot j / H_free := by
          intro j; dsimp only [w_slot, d_inner]; exact (div_div _ _ _).symm
        have hz_env : (∑ j ∈ T_keep, D.ell j / d_inner) ≤ S.envPrev r_H := by
          have hsum_eq : (∑ j ∈ T_keep, D.ell j / d_inner) = (∑ j ∈ T_keep, w_slot j) / H_free := by
            simp_rw [hw_div_eq]; exact (Finset.sum_div T_keep w_slot H_free).symm
          have hlt_prev : (∑ j ∈ T_keep, w_slot j) / H_free < S.prevLine r_H := by
            rw [div_lt_iff₀ hHf_pos]
            have hid : S.prevLine r_H * H_free = b_prev := by
              dsimp only [b_prev, r_H]; unfold StageStepSpec.prevLine
              field_simp [hHf_pos.ne']
            rwa [hid]
          rw [hsum_eq]
          exact hlt_prev.le.trans (hS.env_prev_bounds hhigh r_H hrH_lo hrH_hi).1
        let ell_in : ↥T_keep → ℝ := fun j => D.ell j.val / d_inner
        have hell_in_eq : ell_in = fun j : ↥T_keep => w_slot j.val / H_free :=
          funext fun j => hw_div_eq j.val
        obtain ⟨hUH_ell, hdisj_keep, hlarge_U⟩ := slot_gates T_keep
        have hUH_ell_in : ∀ j : Fin D.N, U_H ^ (D.ell j / d_inner) = U ^ (w_slot j) := by
          intro j; rw [hw_div_eq j]; dsimp only [U_H]
          rw [← Real.rpow_mul hU_pos.le, mul_div_cancel₀ _ hHf_pos.ne']
        have hdisj_in : (((Finset.univ : Finset ↥T_keep) : Set ↥T_keep).PairwiseDisjoint
            (fun j : ↥T_keep => InverseInitialPhysicalSlots.livePrimes F_dual.modulus ⊤ F_dual.W 2
              (U_H ^ (ell_in j)))) := by
          rw [hell_in_eq]; exact hdisj_keep
        have hlarge_in : ∀ j ∈ T_keep,
            ((deletedBase data).modulus.absNorm : ℝ) < U_H ^ (D.ell j / d_inner) :=
          fun j hj => (hUH_ell_in j).symm ▸ hlarge_U j hj
        -- Exact dual-scale identity `U_H ^ (3 / (2 * d_inner)) = Z_dual`!
        have hZd_in_eq : U_H ^ (3 / (2 * d_inner)) = Z_dual := by
          dsimp only [U_H, Z_dual, d_inner]
          rw [← Real.rpow_mul hU_pos.le]
          congr 1; field_simp [hd_pos.ne', hHf_pos.ne']
        have hexp_Zd : 1 ≤ 3 / (2 * d_outer) := (one_le_div (by positivity)).mpr (by linarith only [hd_hi])
        have hZd_ge_U : U ≤ Z_dual :=
          (Real.rpow_one U).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_Zd)
        have hZd1 : 1 < Z_dual := hU1.trans_le hZd_ge_U
        have hZd_pos : 0 < Z_dual := zero_lt_one.trans hZd1
        have h2_Zd_τ : 2 ≤ Z_dual ^ (τ_prev / 2) := by
          have h2U := hU_τ2 U (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hU)
          exact h2U.trans (Real.rpow_le_rpow hU_pos.le hZd_ge_U (half_pos hτ_prev_pos).le)
        have hζ_im_in : |ζ.im| ≤ (1 / 2 : ℝ) * (U_H ^ (3 / (2 * d_inner))) ^ τ_prev := by
          rw [hZd_in_eq]
          have h1 : Z_dual ^ τ_dual ≤ Z_dual ^ (τ_prev / 2) :=
            Real.rpow_le_rpow_of_exponent_le hZd1.le (by linarith only [hτ_prev_le])
          have hprod : 2 * Z_dual ^ τ_dual ≤ Z_dual ^ τ_prev := by
            calc 2 * Z_dual ^ τ_dual ≤ Z_dual ^ (τ_prev / 2) * Z_dual ^ (τ_prev / 2) :=
                  mul_le_mul h2_Zd_τ h1 (Real.rpow_nonneg hZd_pos.le _) (Real.rpow_nonneg hZd_pos.le _)
              _ = Z_dual ^ τ_prev := by rw [← Real.rpow_add hZd_pos]; congr 1; ring
          linarith only [hζ_im, hprod]
        have hdel_val :
            (∑ x ∈ rows_O,
              ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ => F_dual.W)
                U_H r_H 0 0 bf (fun _ => 2) ell_in (fun _ => ζ) x‖ ^ 2) ≤
            C_p * U_H ^ (1 + m_prev * D_dual.t) * ((1 + ‖-s‖) ^ deg_p) ^ 2 := by
          simpa only [hshift1 r_H] using hm_p hhigh U_H ((le_max_left _ _).trans hUH_ge)
            hd_in_lo hd_in_hi hrH_lo hrH_hi T_keep hz_env hdisj_in hlarge_in
            ζ hζ_re hζ_im_in 1 h1_mem_div rows_O hrows_O_norm (-s)
        have hnorm_id : ∀ u ∈ rows_bin,
            ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                (childLogTest wFresh s) X' 0 0 *
              ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                F_dual.W 2 (U ^ (w_slot j)) ζ‖ =
            ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ => F_dual.W)
              U_H r_H 0 0 bf (fun _ => 2) ell_in (fun _ => ζ) u.val‖ := by
          intro u _
          have hn := norm_of_oriented_coefficients (targetRow (deletedBase data).inverse u)
            ((data.character ⟨u.val, u.property.1⟩).excludePrimes (excluded data)
              (reflectionExcludedPrimes_prime (basePeriod data)))
            true (fun J => by simpa using targetRow_deletedBase_coeff data u J)
            true (childLogTest wFresh s) X' 0 0 hX'
          simp only [orientedFrequency, neg_zero, ite_self, hor_eq, ← hUH_r] at hn
          have hd_init := deleted_physical_slots_norm_initial data ⟨u.val, u.property.1⟩
            F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ : ↥T_keep => F_dual.W)
            U_H r_H 0 0 bf (fun _ => 1) (fun _ => 2) ell_in (fun _ => ζ) hUH_pos
            (fun y hy => (hs_conj (fun hz => hy (by simp only [childLogTest, hz, zero_mul]))).2)
            (fun _ => F_dual.complex_support)
            (fun j => by rw [one_mul]; exact hlarge_in j.val j.property)
          have hprod_coe : (∏ j : ↥T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U_H ^ (ell_in j)) ζ) =
              ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                F_dual.W 2 (U ^ (w_slot j)) ζ := by
            have heq_j : ∀ j : ↥T_keep, U_H ^ (ell_in j) = U ^ (w_slot j.val) :=
              fun j => hUH_ell_in j.val
            simp_rw [heq_j]
            exact Finset.prod_coe_sort T_keep
              (fun j => HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val F_dual.W 2 (U ^ (w_slot j)) ζ)
          rw [norm_mul, ← hUH_r, hn, ← hprod_coe, ← norm_mul, hd_init]
        let f_srcp : O → ℝ := fun x =>
          ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ => F_dual.W)
            U_H r_H 0 0 bf (fun _ => 2) ell_in (fun _ => ζ) x‖ ^ 2
        have hsum_img : (∑ u ∈ rows_bin, f_srcp u.val) = ∑ x ∈ rows_O, f_srcp x :=
          (Finset.sum_image (f := f_srcp) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)).symm
        have hkept_p :
            (∑ u ∈ rows_bin,
              ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                  (childLogTest wFresh s) X' 0 0 *
                ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                  F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2) ≤
            C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2) := by
          have hC_le : C_p ≤ C_c2 := by dsimp only [C_c2]; nlinarith only [hC_p, hC₁, hC₀, hCu1]
          calc (∑ u ∈ rows_bin,
                ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                    (childLogTest wFresh s) X' 0 0 *
                  ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                    F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2)
              = ∑ x ∈ rows_O, f_srcp x := by
                rw [← hsum_img]
                exact Finset.sum_congr rfl (fun u hu => congrArg (fun x : ℝ => x ^ 2) (hnorm_id u hu))
            _ ≤ C_p * U_H ^ (1 + m_prev * D_dual.t) * ((1 + ‖-s‖) ^ deg_p) ^ 2 := hdel_val
            _ ≤ C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hUH_pos.le _))
                  h1s_degp (sq_nonneg _) (mul_nonneg hCc2_pos.le (Real.rpow_nonneg hUH_pos.le _))
        have hexp_p := hS.case2_prev_keep_bound (H_free := H_free) (r_eff := r_act)
          (z_keep := ∑ j ∈ T_keep, w_slot j) (mesh_err := 2 * D_dual.t)
          hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ'0 hzc0 hν0 hcase'
          rfl hract0 hract_pos (by rw [hzT'_eq]; exact hzT_act0)
          (by rw [hzT'_eq]; exact hTk_lo)
        rw [hzT'_eq] at hexp_p
        exact combine_keep T_keep hTk_sub hkept_p hexp_p
      · -- Subbranch 2b: Stage-0 `deleted_source_energy` fallback on `wConj` at `r_eff = r_act`.
        let b0_act : ℝ := min ((H_free - r_act) / 2) ((3 * H_free - 2 * r_act) / 8)
        have hb0_gt : 3 * D_dual.t < b0_act := by
          dsimp only [b0_act]; apply lt_min <;> linarith only [hract_lt, hract0, ht0]
        obtain ⟨T_keep, hTk_sub, hTk_lo, hTk_lt⟩ := pick_keep b0_act hb0_gt
        let ell_H : ↥T_keep → ℝ := fun j => w_slot j.val / H_free
        obtain ⟨hUH_ell, hdisj_keep, hlarge_U⟩ := slot_gates T_keep
        have hlarge_keep : ∀ j : ↥T_keep, ((deletedBase data).modulus.absNorm : ℝ) < U_H ^ (ell_H j) :=
          fun j => (hUH_ell j).symm ▸ hlarge_U j.val j.property
        have hell_H0 : ∀ j : ↥T_keep, 0 ≤ ell_H j :=
          fun j => div_nonneg (hw_nn j.val (hTk_sub j.property)) hHf_pos.le
        have hsum_ell_H : (∑ j : ↥T_keep, ell_H j) = (∑ j ∈ T_keep, w_slot j) / H_free := by
          dsimp only [ell_H]; rw [← Finset.sum_div]
          exact congrArg (fun x => x / H_free) (Finset.sum_coe_sort T_keep w_slot)
        have hcard_Tk : Fintype.card ↥T_keep ≤ D.N := by
          rw [Fintype.card_coe]; exact (Finset.card_le_univ T_keep).trans_eq (Fintype.card_fin D.N)
        have hcap1 : r_H + 2 * (∑ j : ↥T_keep, ell_H j) < 1 := by
          rw [hsum_ell_H]
          have hlt1 : ∑ j ∈ T_keep, w_slot j < (H_free - r_act) / 2 := hTk_lt.trans_le (min_le_left _ _)
          have hsum_num : r_act + 2 * (∑ j ∈ T_keep, w_slot j) < H_free := by linarith only [hlt1]
          calc r_act / H_free + 2 * ((∑ j ∈ T_keep, w_slot j) / H_free)
              = (r_act + 2 * ∑ j ∈ T_keep, w_slot j) / H_free := by ring
            _ < 1 := (div_lt_one hHf_pos).mpr hsum_num
        have hcap2 : 2 * r_H + 8 * (∑ j : ↥T_keep, ell_H j) < 3 := by
          rw [hsum_ell_H]
          have hlt2 : ∑ j ∈ T_keep, w_slot j < (3 * H_free - 2 * r_act) / 8 := hTk_lt.trans_le (min_le_right _ _)
          have hsum_num : 2 * r_act + 8 * (∑ j ∈ T_keep, w_slot j) < 3 * H_free := by linarith only [hlt2]
          calc 2 * (r_act / H_free) + 8 * ((∑ j ∈ T_keep, w_slot j) / H_free)
              = (2 * r_act + 8 * ∑ j ∈ T_keep, w_slot j) / H_free := by ring
            _ < 3 := (div_lt_iff₀ hHf_pos).mpr hsum_num
        have hdel_val :
            (∑ x ∈ rows_O,
              ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ => F_dual.W)
                U_H r_H 0 0 bf (fun _ => 2) ell_H (fun _ => ζ) x‖ ^ 2) ≤
            C₁ * U_H ^ (1 + D_dual.t) * ((1 + ‖-s‖) ^ deg₁) ^ 2 := by
          simpa only [hshift1 r_H] using hm₁ U_H (((le_max_left U₁ U₀).trans (le_max_right _ _)).trans hUH_ge)
            hcard_Tk F_dual.modulus ⊤ ell_H (fun _ => ζ) hell_H0 (fun _ => by rw [hζ_re]; norm_num)
            hdisj_keep hlarge_keep r_H hrH0 hcap1 hcap2 1 h1_mem_div rows_O hrows_O_norm (-s)
        have hnorm_id : ∀ u ∈ rows_bin,
            ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                (childLogTest wFresh s) X' 0 0 *
              ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                F_dual.W 2 (U ^ (w_slot j)) ζ‖ =
            ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ => F_dual.W)
              U_H r_H 0 0 bf (fun _ => 2) ell_H (fun _ => ζ) u.val‖ := by
          intro u _
          have hn := norm_of_oriented_coefficients (targetRow (deletedBase data).inverse u)
            ((data.character ⟨u.val, u.property.1⟩).excludePrimes (excluded data)
              (reflectionExcludedPrimes_prime (basePeriod data)))
            true (fun J => by simpa using targetRow_deletedBase_coeff data u J)
            true (childLogTest wFresh s) X' 0 0 hX'
          simp only [orientedFrequency, neg_zero, ite_self, hor_eq, ← hUH_r] at hn
          have hd_init := deleted_physical_slots_norm_initial data ⟨u.val, u.property.1⟩
            F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ : ↥T_keep => F_dual.W)
            U_H r_H 0 0 bf (fun _ => 1) (fun _ => 2) ell_H (fun _ => ζ) hUH_pos
            (fun y hy => (hs_conj (fun hz => hy (by simp only [childLogTest, hz, zero_mul]))).2)
            (fun _ => F_dual.complex_support) (fun j => by rw [one_mul]; exact hlarge_keep j)
          have hprod_coe : (∏ j : ↥T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U_H ^ (ell_H j)) ζ) =
              ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                F_dual.W 2 (U ^ (w_slot j)) ζ :=
            (Finset.prod_congr rfl (fun j _ => by dsimp only [ell_H]; rw [hUH_ell j])).trans
              (Finset.prod_coe_sort T_keep
                (fun j => HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val F_dual.W 2 (U ^ (w_slot j)) ζ))
          rw [norm_mul, ← hUH_r, hn, ← hprod_coe, ← norm_mul, hd_init]
        let f_src1 : O → ℝ := fun x =>
          ‖deletedSelectedSource data F_dual.modulus ⊤ (childLogTest wConj (-s)) (fun _ => F_dual.W)
            U_H r_H 0 0 bf (fun _ => 2) ell_H (fun _ => ζ) x‖ ^ 2
        have hsum_img : (∑ u ∈ rows_bin, f_src1 u.val) = ∑ x ∈ rows_O, f_src1 x :=
          (Finset.sum_image (f := f_src1) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)).symm
        have hkept_1 :
            (∑ u ∈ rows_bin,
              ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                  (childLogTest wFresh s) X' 0 0 *
                ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                  F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2) ≤
            C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2) := by
          have hC_le : C₁ ≤ C_c2 := by dsimp only [C_c2]; nlinarith only [hC_p, hC₁, hC₀, hCu1]
          calc (∑ u ∈ rows_bin,
                ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
                    (childLogTest wFresh s) X' 0 0 *
                  ∏ j ∈ T_keep, HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
                    F_dual.W 2 (U ^ (w_slot j)) ζ‖ ^ 2)
              = ∑ x ∈ rows_O, f_src1 x := by
                rw [← hsum_img]
                exact Finset.sum_congr rfl (fun u hu => congrArg (fun x : ℝ => x ^ 2) (hnorm_id u hu))
            _ ≤ C₁ * U_H ^ (1 + D_dual.t) * ((1 + ‖-s‖) ^ deg₁) ^ 2 := hdel_val
            _ ≤ C_c2 * U_H ^ (1 + m_prev * D_dual.t) * (1 + |s|) ^ (2 * J_c2) :=
                mul_le_mul (mul_le_mul hC_le hUH_1_le_m (Real.rpow_nonneg hUH_pos.le _) hCc2_pos.le)
                  h1s_deg₁ (sq_nonneg _) (mul_nonneg hCc2_pos.le (Real.rpow_nonneg hUH_pos.le _))
        have htrig_act : S.is_higher = false ∨ H_free ≤ 4 / 5 ∨
            (S.is_higher = true ∧ r_act ≤ S.r_prev_lo * H_free) ∨
            (457 / 625) * H_free ≤ r_act := by
          cases hh : S.is_higher
          · exact Or.inl rfl
          · by_cases h45 : H_free ≤ 4 / 5
            · exact Or.inr (Or.inl h45)
            · by_cases hrp : r_act ≤ S.r_prev_lo * H_free
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, hrp⟩))
              · have h457 : (457 / 625) * H_free < r_act := not_le.mp (fun hle =>
                  h_inner ⟨hh, (not_le.mp h45).le, (not_le.mp hrp).le, hle⟩)
                exact Or.inr (Or.inr (Or.inr h457.le))
        have hexp_1 := hS.case2_stage0_keep_bound (H_free := H_free) (r_eff := r_act)
          (z_keep := ∑ j ∈ T_keep, w_slot j) (mesh_err := 2 * D_dual.t)
          hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ'0 hzc0 hν0 hcase'
          rfl hHf_pos.le hract0 (by linarith only [hract_lt, ht0]) hract_pos htrig_act
          (by rw [hzT'_eq]; exact hzT_act0)
          (by rw [hzT'_eq]; exact hTk_lo)
        rw [hzT'_eq] at hexp_1
        exact combine_keep T_keep hTk_sub hkept_1 hexp_1

/-- **Stage-step Case 3 buffered-bin bound (`S.nu_lo ≤ 2*a - 1 ≤ 3/4` and `z_J + z_coll ≤ θ * S.jCap r`):**
Combines `dual_case3_pointwise_polynomial_bound_wide`, `dual_ray_prime_bin_supply_wide`,
`uncalibrated_subset_slot_row_count_wide` (supplied via `StageStepValid.convex_slot_supply_with_ell`),
and `StageStepValid.convex_large_value_with_ell` (`-1/3000` saving). -/
theorem dual_case3_bin_bound_step
    (S : StageStepSpec) (hS : StageStepValid S)
    (hβ51 : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta)
    (D D_dual : Parameters.HighData subDelta)
    (h2000_eps : 2000 * D_dual.ε ≤ D_dual.t)
    (h2000_e : 2000 * D_dual.e ≤ D_dual.t)
    (hfine_dual : ∀ k, D_dual.ell k ≤ detectorMesh subDelta D_dual.t / 200)
    (emb : Fin D.N ↪ Fin D_dual.N)
    (hemb : ∀ j, D_dual.ell (emb j) = (2 / 3 : ℝ) * D.ell j)
    (F_dual : ProbeFinalAssembly.SourceData D_dual)
    (wFresh : 𝓢(ℝ, ℂ)) {af bf B_w : ℝ} (haf : 0 < af) (habf : af ≤ bf) (hBw0 : 0 ≤ B_w)
    (hs_w : Function.support (wFresh : ℝ → ℂ) ⊆ Set.Icc af bf) (hBw : ∀ y, ‖wFresh y‖ ≤ B_w)
    {τ_cap : ℝ} (hτ_cap : 0 < τ_cap) (n_bins : ℕ) :
    ∃ (τ_c3 : ℝ) (J_c3 : ℕ), 0 < τ_c3 ∧ 2 * τ_c3 ≤ D_dual.t ∧ 2 * τ_c3 ≤ τ_cap ∧
      ∀ data : RowData, ∃ C_c3 U_c3 : ℝ, 0 < C_c3 ∧ 1 < U_c3 ∧
      ∀ U : ℝ, U_c3 ≤ U →
      ∀ {d_outer r θ ell z_Jv x6 V₀ z_J z_coll X' : ℝ},
        S.d_lo ≤ d_outer → d_outer ≤ 5 / 6 →
        S.r_lo ≤ r → r ≤ S.r_top →
        0 ≤ θ → θ ≤ 1 →
        0 ≤ ell → ell ≤ 1 / 125 →
        0 ≤ z_Jv → z_Jv ≤ ell →
        0 ≤ x6 → 0 ≤ V₀ → 0 ≤ z_J → 0 ≤ z_coll →
      let u_sel := θ * S.width r
      let H_th := (1 - θ) * 1 + θ * S.dualScale r
      let z_rem_th := (1 - θ) * S.prevLine r + θ * S.remWidth r
      let H_free := H_th - 6 * ell - 6 * x6
      let r_unm := r - V₀ - 3 * ell + z_Jv - z_coll
      let z_T := z_rem_th - z_Jv - z_J - z_coll
      5 / 100 ≤ H_free → H_free ≤ 1 → r_unm ≤ 1 →
      0 < X' → X' ≤ U ^ r_unm →
      z_J + z_coll ≤ θ * S.jCap r →
      ∀ (T' : Finset (Fin D.N)), z_T = ∑ j ∈ T', D.ell j / d_outer →
      let Z_dual := U ^ (3 / (2 * d_outer))
      ∀ {i_bin : ℕ} {a : ℝ}, 1 ≤ i_bin → i_bin ≤ n_bins →
        S.nu_lo ≤ 2 * a - 1 → 2 * a - 1 ≤ 3 / 4 →
      ∀ (rows_bin : Finset FreeRow),
        (∀ u ∈ rows_bin, Z_dual ^ (1 / 100 : ℝ) ≤ rowNorm u ∧ rowNorm u ≤ U ^ H_free) →
        (∀ u ∈ rows_bin, detectorMaximum
          (sourceDetectorFamily F_dual.S F_dual.exclusions.prime (deletedBase data).inverse u
            (rayCubeFamily F_dual.modulus ⊤ le_top u))
          (3 * (i_bin + 1 : ℕ) * Z_dual ^ τ_c3) < a + 2 * D_dual.e) →
        (∀ u ∈ rows_bin, a ≤ detectorMaximum
          (sourceDetectorFamily F_dual.S F_dual.exclusions.prime (deletedBase data).inverse u
            (rayCubeFamily F_dual.modulus ⊤ le_top u))
          ((3 * i_bin : ℕ) * Z_dual ^ τ_c3)) →
      ∀ (ζ : ℂ), ζ.re = 17 / 50 → |ζ.im| ≤ Z_dual ^ τ_c3 →
      ∀ s : ℝ,
        (∑ u ∈ rows_bin,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
              (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
          C_c3 * U ^ (1 - 3 * ell - 5 * u_sel - x6) * (1 + |s|) ^ (2 * J_c3) := by
  letI : Fintype (RayQuotient.Characters F_dual.modulus ⊤) := Fintype.ofFinite _
  have hbf_pos : 0 < bf := haf.trans_le habf
  obtain ⟨τ_c3, K_cnt, hτ_pos, hτ_le, hτ_cap_le, hK_cnt, hcnt_all⟩ :=
    uncalibrated_subset_slot_row_count_wide hβ51 D_dual hfine_dual F_dual hτ_cap n_bins
  have hray_all := dual_ray_prime_bin_supply_wide D D_dual emb hemb F_dual hτ_pos hτ_le n_bins
  obtain ⟨J_c3, hpol_all⟩ := dual_case3_pointwise_polynomial_bound_wide D_dual F_dual
    wFresh haf habf hBw0 hs_w hBw hτ_pos hτ_le n_bins
  refine ⟨τ_c3, J_c3, hτ_pos, hτ_le, hτ_cap_le, ?_⟩
  intro data
  let η_base := (deletedBase data).inverse
  obtain ⟨C0_cnt, hC0_cnt, hcnt_ev⟩ := hcnt_all η_base
  obtain ⟨Z_cnt, hZ_cnt⟩ := eventually_atTop.mp hcnt_ev
  obtain ⟨U_ray, hU_ray1, hray⟩ := hray_all data
  obtain ⟨C_pol, U_pol, hC_pol, _hU_pol1, hpol_bound⟩ := hpol_all data
  have hbf_ev : ∀ᶠ U : ℝ in atTop, U ^ (-(1 / 10000 : ℝ)) ≤ bf⁻¹ := by
    have h1 : ∀ᶠ U : ℝ in atTop, bf ≤ U ^ (1 / 10000 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).eventually (eventually_ge_atTop bf)
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with U hUb hU1
    rw [Real.rpow_neg (zero_lt_one.trans hU1).le]
    exact inv_anti₀ hbf_pos hUb
  obtain ⟨U_bf, hU_bf⟩ := eventually_atTop.mp hbf_ev
  let U_c3 : ℝ := max (max U_ray U_bf) (max 2 (max Z_cnt U_pol))
  have hU_c3_1 : 1 < U_c3 := lt_of_lt_of_le hU_ray1 ((le_max_left _ _).trans (le_max_left _ _))
  let M_lbl_max : ℕ := 4 + ⌈(1 : ℝ) / D_dual.t⌉₊
  let C_bins : ℝ := (M_lbl_max : ℝ) ^ D_dual.N
  have hCbins_pos : 0 < C_bins := by dsimp only [C_bins, M_lbl_max]; positivity
  let C_c3 : ℝ := C_pol * C_bins * K_cnt * C0_cnt + 1
  have hCc3_pos : 0 < C_c3 := by
    have : 0 ≤ C_pol * C_bins * K_cnt * C0_cnt :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_pol.le hCbins_pos.le) hK_cnt.le) hC0_cnt.le
    dsimp only [C_c3]; linarith
  refine ⟨C_c3, U_c3, hCc3_pos, hU_c3_1, ?_⟩
  intro U hU d_outer r θ ell z_Jv x6 V₀ z_J z_coll X'
    hd_lo_S hd_hi hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ0 hzc0
    u_sel H_th z_rem_th H_free r_unm z_T hHf_lo hHf_hi hrunm1 hX' hX'_le hzJ_cap
    T' hzT_sum Z_dual i_bin a hi_lo hi_hi hν_lo hν_hi rows_bin hrows_norm hnext hcurr
    ζ hζ_re hζ_im s
  have hd_lo : 8 / 25 ≤ d_outer := hS.d_lo_bounds.1.trans hd_lo_S
  have hnu_25 : 2 / 5 ≤ 2 * a - 1 := hS.nu_bounds.1.trans hν_lo
  have hU1 : 1 < U := hU_c3_1.trans_le hU
  have hU_pos : 0 < U := zero_lt_one.trans hU1
  have hd_pos : 0 < d_outer := by linarith only [hd_lo]
  have ha_lo : 51 / 100 ≤ a := by linarith only [hnu_25]
  have ha_hi : a ≤ 1 := by linarith only [hν_hi]
  have ht_pos := D_dual.t_pos
  have ht_small := D_dual.t_small
  have heps_pos := D_dual.epsilon_pos
  have he_pos := D_dual.e_pos
  have hchild_supp : ∀ y, childLogTest wFresh s y ≠ 0 → y ≤ bf :=
    fun y hy => (hs_w (fun hz => hy (by simp only [childLogTest, hz, zero_mul]))).2
  by_cases hlt_bf : bf * X' < 1
  · have hsum0 : (∑ u ∈ rows_bin,
        ‖HeckeDyadic.polynomial (targetRow η_base u) true (childLogTest wFresh s) X' 0 0 *
          ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      rw [polynomial_eq_zero_of_mul_lt_one _ _ hX' hchild_supp hlt_bf, zero_mul, norm_zero, sq, zero_mul]
    rw [hsum0]
    exact mul_nonneg (mul_nonneg hCc3_pos.le (Real.rpow_nonneg hU_pos.le _)) (by positivity)
  · have hbfX : 1 ≤ bf * X' := not_lt.mp hlt_bf
    have hrunm_lo : -(1 / 10000 : ℝ) ≤ r_unm := by
      have h1 : U ^ (-(1 / 10000 : ℝ)) ≤ bf⁻¹ :=
        hU_bf U (((le_max_right _ _).trans (le_max_left _ _)).trans hU)
      have h2 : bf⁻¹ ≤ X' := (inv_le_iff_one_le_mul₀ hbf_pos).mpr (by rwa [mul_comm])
      exact (Real.rpow_le_rpow_left_iff hU1).mp ((h1.trans h2).trans hX'_le)
    have hexp_Zd : 1 ≤ 3 / (2 * d_outer) := (one_le_div (by positivity)).mpr (by linarith only [hd_hi])
    have hZd_ge_U : U ≤ Z_dual :=
      (Real.rpow_one U).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_Zd)
    have hZd_cnt : Z_cnt ≤ Z_dual :=
      ((le_max_left Z_cnt U_pol).trans ((le_max_right 2 _).trans ((le_max_right _ _).trans hU))).trans hZd_ge_U
    have hU_ge_pol : U_pol ≤ U :=
      ((le_max_right Z_cnt U_pol).trans ((le_max_right 2 _).trans (le_max_right _ _))).trans hU
    obtain ⟨hZd1, hcntZ⟩ := hZ_cnt Z_dual hZd_cnt
    have hZd_pos : 0 < Z_dual := zero_lt_one.trans hZd1
    have hpol_pt : ∀ u ∈ rows_bin,
        ‖HeckeDyadic.polynomial (targetRow η_base u) true (childLogTest wFresh s) X' 0 0‖ ^ 2 ≤
          C_pol * U ^ ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) *
            (1 + |s|) ^ (2 * J_c3) :=
      fun u hu => hpol_bound U hU_ge_pol hd_lo hd_hi hHf_hi hrunm_lo hrunm1 hX' hX'_le
        hi_lo hi_hi ha_lo ha_hi u (hrows_norm u hu).1 (hrows_norm u hu).2 (hnext u hu) s
    let S_rem' : Finset (Fin D_dual.N) := T'.map emb
    have hsup0 := hS.convex_slot_supply_with_ell hr0 hr1 hθ0 hθ1 hell0 hell1 hJv hx6
      hν_lo hν_hi (x := 0) le_rfl (by norm_num) hzJ_cap
    have hzT_pos : 0 < z_T := by
      have hw0 := (stage0_witness_widths_nonneg_25_34 hnu_25 hν_hi (x := 0) le_rfl (by norm_num)).1
      have hHf_w0 : 0 ≤ H_free * ((1 - stage1Crossing (2 * a - 1) 0) / 2) :=
        mul_nonneg (by linarith only [hHf_lo]) hw0
      have hsup0_1 : H_free * ((1 - stage1Crossing (2 * a - 1) 0) / 2) + 1 / 10000 ≤ z_T := by
        have h1 := hsup0.1
        rwa [mul_div_assoc] at h1
      linarith only [hsup0_1, hHf_w0]
    have hT_ne : T'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hzT_sum
      linarith only [hzT_pos, hzT_sum]
    have hS_ne : S_rem'.Nonempty := hT_ne.map
    let d_dual : ℝ := (2 / 3) * d_outer * H_free
    let d_ray : ℝ := d_dual + D_dual.t
    have hd_ray_lo : 1 / 100 ≤ d_ray := by
      dsimp only [d_ray, d_dual]; nlinarith only [hd_lo, hHf_lo, ht_pos]
    have hd_ray_pos : 0 < d_ray := by linarith only [hd_ray_lo]
    have hd_ray_hi : d_ray ≤ 4 / 5 := by
      dsimp only [d_ray, d_dual]; nlinarith only [hd_lo, hd_hi, hHf_lo, hHf_hi, ht_small]
    let U_d : ℝ := Z_dual ^ d_ray
    have hUd_gt1 : 1 < U_d := Real.one_lt_rpow hZd1 hd_ray_pos
    let widths_d : Fin D_dual.N → ℝ := fun k => D_dual.ell k / d_ray
    have hUd_width_eq : ∀ j : Fin D.N, U_d ^ (widths_d (emb j)) = U ^ (D.ell j / d_outer) := by
      intro j; dsimp only [U_d, Z_dual, widths_d]
      rw [← Real.rpow_mul hZd_pos.le, mul_div_cancel₀ _ hd_ray_pos.ne', hemb j,
        ← Real.rpow_mul hU_pos.le]
      congr 1; field_simp [hd_pos.ne']
    have hsum_widths_d : (∑ k ∈ S_rem', widths_d k) = ((2 / 3) * d_outer / d_ray) * z_T := by
      dsimp only [S_rem', widths_d]
      rw [Finset.sum_map, hzT_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [hemb j]; field_simp [hd_pos.ne', hd_ray_pos.ne']
    let phys_fn := physical F_dual.modulus ⊤ (fun u : FreeRow => u.val)
      (fun _ x => (F_dual.w x : ℂ)) (fun _ => 2) widths_d (fun _ => ζ) U_d
    have hphys_eq : ∀ u : FreeRow, ∀ j : Fin D.N,
        phys_fn u (emb j) = HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
          F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ := by
      intro u j; dsimp only [phys_fn, physical]
      have hW_eq : (fun x : ℝ => (F_dual.w x : ℂ)) = (F_dual.W : ℝ → ℂ) :=
        funext (fun x => (F_dual.complex_eq x).symm)
      rw [hW_eq, hUd_width_eq j]
    let lbl_of : FreeRow → BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t :=
      HeckeDetectorFiberPartition.amplitudeLabel S_rem' U_d ((2 * a - 1) / 2) D_dual.t
        D_dual.t_pos widths_d phys_fn
    have hcard_labels : (HeckePrimeAmplitudeBins.labels ((2 * a - 1) / 2) D_dual.t).card ≤ M_lbl_max := by
      unfold HeckePrimeAmplitudeBins.labels
      let S_img : Finset ℝ := (Finset.Icc (0 : ℤ) ⌈((2 * a - 1) / 2) / D_dual.t⌉).image
        (fun n : ℤ => D_dual.t * (n : ℝ))
      change (insert 0 (insert ((2 * a - 1) / 2) S_img)).card ≤ M_lbl_max
      have h1 : (insert 0 (insert ((2 * a - 1) / 2) S_img)).card ≤
          2 + (Finset.Icc (0 : ℤ) ⌈((2 * a - 1) / 2) / D_dual.t⌉).card := by
        have hc0 := Finset.card_insert_le (0 : ℝ) (insert ((2 * a - 1) / 2) S_img)
        have hc1 := Finset.card_insert_le ((2 * a - 1) / 2) S_img
        have hc2 : S_img.card ≤ (Finset.Icc (0 : ℤ) ⌈((2 * a - 1) / 2) / D_dual.t⌉).card :=
          Finset.card_image_le
        omega
      have hceil_le : ⌈((2 * a - 1) / 2) / D_dual.t⌉ ≤ (⌈(1 : ℝ) / D_dual.t⌉₊ : ℤ) := by
        apply Int.ceil_le.mpr
        have hle1 : ((2 * a - 1) / 2) / D_dual.t ≤ (1 : ℝ) / D_dual.t :=
          div_le_div_of_nonneg_right (by linarith only [hν_hi]) ht_pos.le
        exact hle1.trans (Nat.le_ceil _)
      have hIcc_card : (Finset.Icc (0 : ℤ) ⌈((2 * a - 1) / 2) / D_dual.t⌉).card ≤
          1 + ⌈(1 : ℝ) / D_dual.t⌉₊ := by
        have hsub : Finset.Icc (0 : ℤ) ⌈((2 * a - 1) / 2) / D_dual.t⌉ ⊆
            Finset.Icc (0 : ℤ) (⌈(1 : ℝ) / D_dual.t⌉₊ : ℤ) :=
          Finset.Icc_subset_Icc_right hceil_le
        refine (Finset.card_le_card hsub).trans ?_
        rw [Int.card_Icc]; omega
      dsimp only [M_lbl_max]; omega
    have hcard_BinLabel : (Fintype.card (BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t) : ℝ) ≤ C_bins := by
      have hc : Fintype.card (BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t) ≤ M_lbl_max ^ D_dual.N := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
        calc (HeckePrimeAmplitudeBins.labels ((2 * a - 1) / 2) D_dual.t).card ^ S_rem'.card
            ≤ M_lbl_max ^ S_rem'.card := Nat.pow_le_pow_left hcard_labels _
          _ ≤ M_lbl_max ^ D_dual.N := Nat.pow_le_pow_right (by dsimp only [M_lbl_max]; omega)
              ((Finset.card_le_univ S_rem').trans_eq (Fintype.card_fin D_dual.N))
      dsimp only [C_bins]; exact_mod_cast hc
    have hbin_sum : ∀ bin_rem : BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t,
        let rows_f := rows_bin.filter (fun u => lbl_of u = bin_rem)
        (∑ u ∈ rows_f, ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
          F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
        K_cnt * C0_cnt * U ^ (1 - 3 * ell - 5 * u_sel - x6 -
          ((2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000)) := by
      intro bin_rem rows_f
      by_cases hne_f : rows_f.Nonempty
      · obtain ⟨u_wit, hu_wit⟩ := hne_f
        let q_rem := weightedMean S_rem' widths_d (binValue S_rem' ((2 * a - 1) / 2) D_dual.t bin_rem)
        let δ := 2 * a - 1
        let x_rem := q_rem / δ
        have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hnu_25]
        have hδ_56 : δ ≤ 5 / 6 := by dsimp only [δ]; linarith only [hν_hi]
        have hw_pos_d : ∀ k ∈ S_rem', 0 < widths_d k :=
          fun k _ => div_pos (D_dual.slots_bounds k).1 hd_ray_pos
        have hL_rem_pos : 0 < ∑ k ∈ S_rem', widths_d k := Finset.sum_pos hw_pos_d hS_ne
        have hbins_f : ∀ u ∈ rows_f, ∀ k ∈ S_rem',
            HeckePrimeAmplitudeBins.amplitude (U_d ^ (widths_d k)) ((2 * a - 1) / 2) D_dual.t
              (phys_fn u k) = binValue S_rem' ((2 * a - 1) / 2) D_dual.t bin_rem k := by
          intro u hu k hk
          have he := (Finset.mem_filter.mp hu).2
          have hv := congrArg (fun f : BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t => (f ⟨k, hk⟩).val) he
          simpa only [lbl_of, HeckeDetectorFiberPartition.amplitudeLabel, binValue, dif_pos hk] using hv
        have hq_bounds : 0 ≤ q_rem ∧ q_rem ≤ δ / 2 := by
          dsimp only [q_rem, δ]
          apply weightedMean_bounds S_rem' widths_d _ (2 * a - 1)
            (fun k hk => (hw_pos_d k hk).le) hL_rem_pos
          intro k hk
          rw [← hbins_f u_wit hu_wit k hk]
          exact HeckePrimeAmplitudeBins.amplitude_bounds _ _ _ _ (by linarith only [hnu_25])
        have hx0 : 0 ≤ x_rem := div_nonneg hq_bounds.1 hδ_pos.le
        have hx1 : x_rem ≤ 1 / 2 := (div_le_iff₀ hδ_pos).mpr (by linarith only [hq_bounds.2])
        have hsup_x := hS.convex_slot_supply_with_ell hr0 hr1 hθ0 hθ1 hell0 hell1 hJv hx6
          hν_lo hν_hi hx0 hx1 hzJ_cap
        have hsup_x1 : H_free * (1 - stage1Crossing δ x_rem) / 2 + 1 / 10000 ≤ z_T := hsup_x.1
        have hsup_x2 : H_free * (1 - 2 * ((1 + δ * rowP x_rem / (2 * rowJ δ x_rem)) - stage1Crossing δ x_rem)) *
            (2 / 9) + 1 / 10000 ≤ z_T := hsup_x.2
        let tstar := Endpoint.balancedCutoff δ (1 / 2 - x_rem)
        have htstar_eq : tstar = 1 + δ * rowP x_rem / (2 * rowJ δ x_rem) := by
          have hden : Endpoint.balanceDenominator δ (1 / 2 - x_rem) = rowJ δ x_rem := by
            unfold Endpoint.balanceDenominator Endpoint.denominator Endpoint.primeWeight rowJ rowD rowP
            ring
          have hpw : Endpoint.primeWeight (1 / 2 - x_rem) = rowP x_rem := by
            unfold Endpoint.primeWeight rowP; ring
          dsimp only [tstar]; unfold Endpoint.balancedCutoff; rw [hden, hpw]
        have hqx : δ * x_rem = q_rem := by dsimp only [x_rem]; field_simp [hδ_pos.ne']
        have htb : 1 ≤ tstar ∧ tstar ≤ 3 / 2 := by
          have hc := HeckeDetectorAdaptiveCutoff.cutoff_bounds δ q_rem hδ_pos.le
          rw [HeckeDetectorAdaptiveCutoff.cutoff_eq_balanced δ q_rem hδ_pos hδ_56 hq_bounds.1 hq_bounds.2] at hc
          exact hc
        have hsc : crossing x_rem tstar = stage1Crossing δ x_rem :=
          (stage1_crossing_and_count_eq hδ_pos.le hδ_56 hx0 hx1).1
        have hcb_all := crossing_bounds hx0 hx1 htb.1 htb.2
        have hsup_inv_d : (1 - stage1Crossing δ x_rem) / 2 + 2 * D_dual.t ≤ ∑ k ∈ S_rem', widths_d k := by
          rw [hsum_widths_d]
          let W₁ := (1 - stage1Crossing δ x_rem) / 2
          have hW₁_hi : W₁ ≤ 1 := by
            have hcb1 := hcb_all.1; dsimp only [W₁]; linarith only [hcb1, hsc]
          have hmul_d : (W₁ + 2 * D_dual.t) * d_ray ≤ (2 / 3) * d_outer * z_T := by
            have h1 : H_free * W₁ + 1 / 10000 ≤ z_T := by dsimp only [W₁]; rwa [← mul_div_assoc]
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 / 3) * d_outer by positivity)
            have h3 : (2 / 3) * d_outer * (H_free * W₁ + 1 / 10000) =
                d_dual * W₁ + (2 / 3) * d_outer * (1 / 10000) := by dsimp only [d_dual]; ring
            rw [h3] at h2
            have h4 : (W₁ + 2 * D_dual.t) * d_ray =
                d_dual * W₁ + D_dual.t * W₁ + 2 * D_dual.t * d_ray := by dsimp only [d_ray]; ring
            nlinarith only [h2, h4, ht_pos, ht_small, hd_lo, hd_ray_hi, hW₁_hi]
          exact (le_div_iff₀ hd_ray_pos).mpr hmul_d |>.trans_eq (by ring)
        have hsup_pl_d : (1 - 2 * (tstar - stage1Crossing δ x_rem)) * (2 / 9) + 2 * D_dual.t ≤
            ∑ k ∈ S_rem', widths_d k := by
          rw [hsum_widths_d]
          let W₂ := (1 - 2 * (tstar - stage1Crossing δ x_rem)) * (2 / 9)
          have hW₂_hi : W₂ ≤ 1 := by
            have hcb3 := hcb_all.2.2.1; dsimp only [W₂]; linarith only [hcb3, hsc]
          have hmul_d : (W₂ + 2 * D_dual.t) * d_ray ≤ (2 / 3) * d_outer * z_T := by
            have h1 : H_free * W₂ + 1 / 10000 ≤ z_T := by
              dsimp only [W₂]; rw [htstar_eq, ← mul_assoc]; exact hsup_x2
            have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 / 3) * d_outer by positivity)
            have h3 : (2 / 3) * d_outer * (H_free * W₂ + 1 / 10000) =
                d_dual * W₂ + (2 / 3) * d_outer * (1 / 10000) := by dsimp only [d_dual]; ring
            rw [h3] at h2
            have h4 : (W₂ + 2 * D_dual.t) * d_ray =
                d_dual * W₂ + D_dual.t * W₂ + 2 * D_dual.t * d_ray := by dsimp only [d_ray]; ring
            nlinarith only [h2, h4, ht_pos, ht_small, hd_lo, hd_ray_hi, hW₂_hi]
          exact (le_div_iff₀ hd_ray_pos).mpr hmul_d |>.trans_eq (by ring)
        have hZd_UH : U ^ H_free = Z_dual ^ (d_ray - D_dual.t) := by
          have hd_sub : d_ray - D_dual.t = (2 / 3) * d_outer * H_free := by dsimp only [d_ray, d_dual]; ring
          rw [hd_sub]; dsimp only [Z_dual]; rw [← Real.rpow_mul hU_pos.le]; congr 1; field_simp [hd_pos.ne']
        have hζ_im_2τ : |ζ.im| ≤ Z_dual ^ (2 * τ_c3) :=
          hζ_im.trans (Real.rpow_le_rpow_of_exponent_le hZd1.le (by linarith only [hτ_pos]))
        have hcard_f := hcntZ d_ray hd_ray_lo hd_ray_hi a i_bin hi_hi hnu_25 hν_hi
          S_rem' hS_ne (fun _ => ζ) (fun _ => hζ_re) (fun _ => hζ_im_2τ) bin_rem
          hsup_inv_d hsup_pl_d rows_f
          (fun u hu => ⟨(hrows_norm u (Finset.mem_filter.mp hu).1).1,
            hZd_UH ▸ (hrows_norm u (Finset.mem_filter.mp hu).1).2⟩)
          (fun u hu => hnext u (Finset.mem_filter.mp hu).1)
          (fun u hu => hcurr u (Finset.mem_filter.mp hu).1)
          hbins_f
        have hprod_f : ∀ u ∈ rows_f,
            ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2 ≤
            U ^ ((2 * δ * x_rem + 2 * D_dual.t) * z_T) := by
          intro u hu
          have hu_bin : u ∈ rows_bin := (Finset.mem_filter.mp hu).1
          have hmap_prod : (∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ) = ∏ k ∈ S_rem', phys_fn u k := by
            dsimp only [S_rem']; rw [Finset.prod_map]
            exact Finset.prod_congr rfl (fun j _ => (hphys_eq u j).symm)
          have hQ_upper : ∀ k ∈ S_rem', ‖phys_fn u k‖ ≤ (U_d ^ (widths_d k)) ^ ((2 * a - 1) / 2 + D_dual.t) := by
            intro k hk; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
            rw [hphys_eq u j, hUd_width_eq j]
            exact hray U (((le_max_left _ _).trans (le_max_left _ _)).trans hU)
              hd_lo hd_hi hHf_lo hHf_hi hi_lo hi_hi ha_lo ha_hi
              u (hrows_norm u hu_bin).1 (hrows_norm u hu_bin).2 (hnext u hu_bin) ζ hζ_re hζ_im j
          have hpu := HeckePrimeAmplitudeBins.product_upper S_rem' widths_d (phys_fn u)
            U_d ((2 * a - 1) / 2) D_dual.t hUd_gt1 D_dual.t_pos hw_pos_d hQ_upper
          have hsum_amp : (∑ k ∈ S_rem', widths_d k *
              HeckePrimeAmplitudeBins.amplitude (U_d ^ (widths_d k)) ((2 * a - 1) / 2) D_dual.t (phys_fn u k)) =
              q_rem * ∑ k ∈ S_rem', widths_d k := by
            have h1 : (∑ k ∈ S_rem', widths_d k *
                HeckePrimeAmplitudeBins.amplitude (U_d ^ (widths_d k)) ((2 * a - 1) / 2) D_dual.t (phys_fn u k)) =
                ∑ k ∈ S_rem', widths_d k * binValue S_rem' ((2 * a - 1) / 2) D_dual.t bin_rem k :=
              Finset.sum_congr rfl (fun k hk => by rw [hbins_f u hu k hk])
            rw [h1]; dsimp only [q_rem]; unfold weightedMean
            exact (div_mul_cancel₀ _ hL_rem_pos.ne').symm
          rw [hsum_amp] at hpu
          refine (pow_le_pow_left₀ (norm_nonneg _) (hmap_prod ▸ hpu) 2).trans_eq ?_
          dsimp only [U_d, Z_dual]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.rpow_nonneg hZd_pos.le _),
            ← Real.rpow_mul hZd_pos.le, ← Real.rpow_mul hU_pos.le, hsum_widths_d, ← hqx]
          congr 1; field_simp [hd_pos.ne', hd_ray_pos.ne']; ring
        have hZd_exp : Z_dual ^ (d_ray * Budget.rowCount δ x_rem + 200 * D_dual.ε + 20 * D_dual.t + subDelta) ≤
            U ^ (H_free * Budget.rowCount δ x_rem + 5 * (D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta)) := by
          have hrc_le1 : Budget.rowCount δ x_rem ≤ 1 := by
            have hJ := rowJ_pos hδ_pos.le hδ_56 hx1
            have htb2 := htb.2
            rw [htstar_eq] at htb2
            have hdiv_le : δ * rowP x_rem / (2 * rowJ δ x_rem) ≤ 1 / 2 := by linarith only [htb2]
            have hmul_le := (div_le_iff₀ (show (0 : ℝ) < 2 * rowJ δ x_rem by linarith only [hJ])).mp hdiv_le
            have h56_2δ : 5 / 6 - δ ≤ 2 * δ := by dsimp only [δ]; linarith only [hnu_25]
            have hP_nn : 0 ≤ rowP x_rem := by
              unfold rowP; exact mul_nonneg (by linarith only [hx1]) (by linarith only [hx0, hx1])
            unfold Budget.rowCount
            have hterm_le : (5 / 6 - δ) * δ * rowP x_rem / (2 * rowJ δ x_rem) ≤ δ := by
              rw [div_le_iff₀ (show (0 : ℝ) < 2 * rowJ δ x_rem by linarith only [hJ])]
              calc (5 / 6 - δ) * δ * rowP x_rem
                  = (5 / 6 - δ) * (δ * rowP x_rem) := by ring
                _ ≤ (2 * δ) * (δ * rowP x_rem) :=
                    mul_le_mul_of_nonneg_right h56_2δ (mul_nonneg hδ_pos.le hP_nn)
                _ ≤ (2 * δ) * (1 / 2 * (2 * rowJ δ x_rem)) :=
                    mul_le_mul_of_nonneg_left hmul_le (by linarith only [hδ_pos])
                _ = δ * (2 * rowJ δ x_rem) := by ring
            linarith only [hterm_le]
          have hd_split : d_ray * Budget.rowCount δ x_rem ≤
              d_dual * Budget.rowCount δ x_rem + D_dual.t := by
            dsimp only [d_ray]; rw [add_mul]
            exact add_le_add_right (mul_le_of_le_one_right ht_pos.le hrc_le1) _
          have h5_div : (3 / (2 * d_outer)) ≤ 5 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hd_lo])
          have h3d : (3 / (2 * d_outer)) * d_dual = H_free := by dsimp only [d_dual]; field_simp [hd_pos.ne']
          have herr_nn : 0 ≤ D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta := by
            have := subDelta_pos; positivity
          dsimp only [Z_dual]; rw [← Real.rpow_mul hU_pos.le]
          apply Real.rpow_le_rpow_of_exponent_le hU1.le
          have hmul1 : (3 / (2 * d_outer)) *
              (d_ray * Budget.rowCount δ x_rem + 200 * D_dual.ε + 20 * D_dual.t + subDelta) ≤
              (3 / (2 * d_outer)) *
                (d_dual * Budget.rowCount δ x_rem + D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta) :=
            mul_le_mul_of_nonneg_left
              (by linarith only [hd_split]) (show (0 : ℝ) ≤ 3 / (2 * d_outer) by positivity)
          have hmul2 : (3 / (2 * d_outer)) * (D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta) ≤
              5 * (D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta) :=
            mul_le_mul_of_nonneg_right h5_div herr_nn
          have hlin1 : (3 / (2 * d_outer)) * (d_dual * Budget.rowCount δ x_rem + D_dual.t +
              200 * D_dual.ε + 20 * D_dual.t + subDelta) =
              ((3 / (2 * d_outer)) * d_dual) * Budget.rowCount δ x_rem +
                (3 / (2 * d_outer)) * (D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta) := by ring
          rw [h3d] at hlin1
          linarith only [hmul1, hmul2, hlin1]
        have hcert_lv := hS.convex_large_value_with_ell hr0 hr1 hθ0 hθ1 hell0 hJv0 hJv
          hx6 hV0 hzJ0 hzc0 hν_lo hν_hi hx0 hx1
        have hzT_le1 : z_T ≤ 1 := by
          rw [hzT_sum, ← Finset.sum_div]
          exact ((div_le_div_of_nonneg_right
            ((Finset.sum_le_univ_sum_of_nonneg (fun j => (D.slots_bounds j).1.le)).trans_eq D.slots_sum)
            hd_pos.le).trans ((div_le_iff₀ hd_pos).mpr (by linarith only [hd_lo])))
        have hexp_f : (H_free * Budget.rowCount δ x_rem +
              5 * (D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta)) +
            ((2 * δ * x_rem + 2 * D_dual.t) * z_T) ≤
            1 - 3 * ell - 5 * u_sel - x6 -
              (δ * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000) := by
          have hsubD : subDelta = 1 / 100000000 := rfl
          have h2z : 2 * D_dual.t * z_T ≤ 2 * D_dual.t := by nlinarith only [ht_pos, hzT_le1]
          have hlin_z : (2 * δ * x_rem + 2 * D_dual.t) * z_T =
              2 * x_rem * δ * z_T + 2 * D_dual.t * z_T := by ring
          dsimp only [u_sel, H_free, H_th, r_unm, z_T, z_rem_th, δ] at hcert_lv h2z hlin_z ⊢
          linarith only [hcert_lv, hsubD, h2z, hlin_z, h2000_eps, h2000_e, ht_small, heps_pos, he_pos, ht_pos]
        calc (∑ u ∈ rows_f, ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2)
            ≤ ∑ _u ∈ rows_f, U ^ ((2 * δ * x_rem + 2 * D_dual.t) * z_T) := Finset.sum_le_sum hprod_f
          _ = (rows_f.card : ℝ) * U ^ ((2 * δ * x_rem + 2 * D_dual.t) * z_T) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K_cnt * C0_cnt * Z_dual ^ (d_ray * Budget.rowCount δ x_rem + 200 * D_dual.ε + 20 * D_dual.t + subDelta)) *
                U ^ ((2 * δ * x_rem + 2 * D_dual.t) * z_T) :=
              mul_le_mul_of_nonneg_right hcard_f (Real.rpow_nonneg hU_pos.le _)
          _ ≤ (K_cnt * C0_cnt * U ^ (H_free * Budget.rowCount δ x_rem +
                5 * (D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta))) *
              U ^ ((2 * δ * x_rem + 2 * D_dual.t) * z_T) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hZd_exp (mul_nonneg hK_cnt.le hC0_cnt.le))
                (Real.rpow_nonneg hU_pos.le _)
          _ = K_cnt * C0_cnt * U ^ ((H_free * Budget.rowCount δ x_rem +
                5 * (D_dual.t + 200 * D_dual.ε + 20 * D_dual.t + subDelta)) +
                ((2 * δ * x_rem + 2 * D_dual.t) * z_T)) := by
              rw [mul_assoc, ← Real.rpow_add hU_pos]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_f)
              (mul_nonneg hK_cnt.le hC0_cnt.le)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg hK_cnt.le hC0_cnt.le) (Real.rpow_nonneg hU_pos.le _)
    have hpart_amp :
        (∑ u ∈ rows_bin, ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
          F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) =
        ∑ bin_rem : BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t,
          ∑ u ∈ rows_bin.filter (fun u => lbl_of u = bin_rem),
            ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    let E_pol := (2 * a - 1) * r_unm + 12 * D_dual.e + 20 * D_dual.t + 1 / 10000
    let E_amp := 1 - 3 * ell - 5 * u_sel - x6 - E_pol
    have hamp_tot :
        (∑ u ∈ rows_bin, ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
          F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
        C_bins * K_cnt * C0_cnt * U ^ E_amp := by
      rw [hpart_amp]
      calc _ ≤ ∑ _bin : BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t, (K_cnt * C0_cnt * U ^ E_amp) :=
            Finset.sum_le_sum (fun b _ => hbin_sum b)
        _ = (Fintype.card (BinLabel S_rem' ((2 * a - 1) / 2) D_dual.t) : ℝ) *
              (K_cnt * C0_cnt * U ^ E_amp) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ C_bins * (K_cnt * C0_cnt * U ^ E_amp) :=
            mul_le_mul_of_nonneg_right hcard_BinLabel
              (mul_nonneg (mul_nonneg hK_cnt.le hC0_cnt.le) (Real.rpow_nonneg hU_pos.le _))
        _ = _ := by ring
    calc (∑ u ∈ rows_bin,
          ‖HeckeDyadic.polynomial (targetRow η_base u) true (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2)
        ≤ ∑ u ∈ rows_bin,
            (C_pol * U ^ E_pol * (1 + |s|) ^ (2 * J_c3)) *
            ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2 := by
          apply Finset.sum_le_sum; intro u hu
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hpol_pt u hu) (sq_nonneg _)
      _ = (C_pol * U ^ E_pol * (1 + |s|) ^ (2 * J_c3)) *
            ∑ u ∈ rows_bin, ‖∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C_pol * U ^ E_pol * (1 + |s|) ^ (2 * J_c3)) *
            (C_bins * K_cnt * C0_cnt * U ^ E_amp) :=
          mul_le_mul_of_nonneg_left hamp_tot
            (mul_nonneg (mul_nonneg hC_pol.le (Real.rpow_nonneg hU_pos.le _)) (by positivity))
      _ = (C_pol * C_bins * K_cnt * C0_cnt) * (U ^ E_pol * U ^ E_amp) *
            (1 + |s|) ^ (2 * J_c3) := by ring
      _ ≤ C_c3 * U ^ (1 - 3 * ell - 5 * u_sel - x6) * (1 + |s|) ^ (2 * J_c3) := by
          rw [← Real.rpow_add hU_pos, show E_pol + E_amp = 1 - 3 * ell - 5 * u_sel - x6 by dsimp only [E_amp]; ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_c3]; linarith only []) (Real.rpow_nonneg hU_pos.le _))
            (by positivity)

/-- **Stage-step master unpunctured sixth-power-free factored `L²` bound:**
Synthesizes `dual_no_slot_branch_bound` (on `S_low` at `H_sub = 5/100` and small `H_free`),
`exists_detector_buffered_bin` + `detectorMaximum_le_seven_eighths`, `dual_case2_bin_bound_step`,
and `dual_case3_bin_bound_step` into a uniform `L²` bound
`≤ C_sf * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) * (1 + |s|) ^ (2 * J_sf)`. -/
theorem dual_sixth_free_factored_energy_step
    (S : StageStepSpec) (hS : StageStepValid S)
    (hβ51 : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta)
    (D D_dual : Parameters.HighData subDelta)
    (h2000_eps : 2000 * D_dual.ε ≤ D_dual.t)
    (h2000_e : 2000 * D_dual.e ≤ D_dual.t)
    (hfine_dual : ∀ k, D_dual.ell k ≤ detectorMesh subDelta D_dual.t / 200)
    (emb : Fin D.N ↪ Fin D_dual.N)
    (hemb : ∀ j, D_dual.ell (emb j) = (2 / 3 : ℝ) * D.ell j)
    (F_dual : ProbeFinalAssembly.SourceData D_dual)
    {m_prev : ℝ} (hm_prev : 1 ≤ m_prev)
    (hPrev : S.is_higher = true →
      EnvDeletedSourceEnergy D D_dual F_dual S.d_prev_lo S.r_prev_lo S.envPrev m_prev)
    (wFresh : 𝓢(ℝ, ℂ)) {af bf B_w : ℝ} (haf : 0 < af) (habf : af ≤ bf) (hBw0 : 0 ≤ B_w)
    (hs_w : Function.support (wFresh : ℝ → ℂ) ⊆ Set.Icc af bf) (hBw : ∀ y, ‖wFresh y‖ ≤ B_w) :
    ∃ (τ_dual : ℝ) (J_sf : ℕ), 0 < τ_dual ∧ 2 * τ_dual ≤ D_dual.t ∧
      ∀ data : RowData, ∃ C_sf U_sf : ℝ, 0 < C_sf ∧ 1 < U_sf ∧
      ∀ U : ℝ, U_sf ≤ U →
      ∀ {d_outer r θ ell z_Jv x6 V₀ z_J z_coll X' : ℝ},
        S.d_lo ≤ d_outer → d_outer ≤ 5 / 6 →
        S.r_lo ≤ r → r ≤ S.r_top →
        0 ≤ θ → θ ≤ 1 →
        0 ≤ ell → ell ≤ 1 / 125 →
        0 ≤ z_Jv → z_Jv ≤ ell →
        0 ≤ x6 → 0 ≤ V₀ → 0 ≤ z_J → 0 ≤ z_coll →
      let u_sel := θ * S.width r
      let H_th := (1 - θ) * 1 + θ * S.dualScale r
      let z_rem_th := (1 - θ) * S.prevLine r + θ * S.remWidth r
      let H_free := H_th - 6 * ell - 6 * x6
      let r_unm := r - V₀ - 3 * ell + z_Jv - z_coll
      let z_T_cap := z_rem_th - z_Jv - z_J - z_coll
      (-D_dual.t) ≤ H_free →
      0 < X' → X' ≤ U ^ r_unm →
      ∀ (T' : Finset (Fin D.N)), (∑ j ∈ T', D.ell j / d_outer) ≤ z_T_cap →
      let Z_dual := U ^ (3 / (2 * d_outer))
      ∀ (S_free : Finset FreeRow), (∀ u ∈ S_free, rowNorm u ≤ U ^ (max 0 H_free)) →
      ∀ (ζ : ℂ), ζ.re = 17 / 50 → |ζ.im| ≤ Z_dual ^ τ_dual →
      ∀ s : ℝ,
        (∑ u ∈ S_free,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
              (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
          C_sf * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
            (1 + |s|) ^ (2 * J_sf) := by
  letI : Fintype (RayQuotient.Characters F_dual.modulus ⊤) := Fintype.ofFinite _
  let n_bins : ℕ := ⌊(49 / 100 : ℝ) / D_dual.e⌋₊ + 1
  have hn_bins_pos : 0 < n_bins := Nat.succ_pos _
  have hn_bins_width : (49 / 100 : ℝ) ≤ (n_bins : ℝ) * D_dual.e := by
    have hlt : (49 / 100 : ℝ) / D_dual.e < (n_bins : ℝ) := by
      dsimp only [n_bins]; push_cast; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ D_dual.e_pos).mp hlt |>.le
  have hsm_conj : ContDiff ℝ ∞ (fun x : ℝ => star (wFresh x)) :=
    Complex.conjCLE.contDiff.comp (wFresh.smooth ⊤)
  have hs_conj : Function.support (fun x : ℝ => star (wFresh x)) ⊆ Set.Icc af bf := by
    intro x hx; rw [Function.mem_support] at hx; exact hs_w (star_ne_zero.mp hx)
  have hprev_opt : ∃ (τ_prev : ℝ) (deg_p : ℕ), 0 < τ_prev ∧
      ∀ data : RowData, ∃ C_p U_p : ℝ, 0 < C_p ∧ 1 < U_p ∧
        (S.is_higher = true →
          ∀ U : ℝ, U_p ≤ U →
          ∀ {d_inner r_orig_in : ℝ},
            S.d_prev_lo ≤ d_inner → d_inner ≤ 5 / 6 →
            S.r_prev_lo ≤ r_orig_in → r_orig_in ≤ 457 / 625 →
          ∀ (selected : Finset (Fin D.N)),
            (∑ j ∈ selected, D.ell j / d_inner) ≤ S.envPrev r_orig_in →
          let ell_sel : ↥selected → ℝ := fun s => D.ell s.val / d_inner
          let Z_dual : ℝ := U ^ (3 / (2 * d_inner))
          (((Finset.univ : Finset ↥selected) : Set ↥selected).PairwiseDisjoint
            (fun s : ↥selected =>
              InverseInitialPhysicalSlots.livePrimes F_dual.modulus ⊤ F_dual.W 2 (U ^ (ell_sel s)))) →
          (∀ j ∈ selected, ((deletedBase data).modulus.absNorm : ℝ) < U ^ (D.ell j / d_inner)) →
          ∀ (ζ_base : ℂ), ζ_base.re = 17 / 50 → |ζ_base.im| ≤ (1 / 2 : ℝ) * Z_dual ^ τ_prev →
          ∀ j_div ∈ idealDivisors (∏ P ∈ excluded data, P),
          ∀ rows : Finset O, (∀ u ∈ rows, ‖ringComplex u‖ ^ 2 ≤ U) →
          ∀ θ : ℝ,
            (∑ u ∈ rows, ‖deletedSelectedSource data F_dual.modulus ⊤
              (childLogTest (fun x => star (wFresh x)) θ)
              (fun _ => F_dual.W) U (shiftedExponent data U r_orig_in j_div) 0 0 bf
              (fun _ => 2) ell_sel (fun _ => ζ_base) u‖ ^ 2) ≤
              C_p * U ^ (1 + m_prev * D_dual.t) * ((1 + ‖θ‖) ^ deg_p) ^ 2) := by
    by_cases hh : S.is_higher = true
    · obtain ⟨τ_p, deg_p, hτ_p, _, hp⟩ := hPrev hh (fun x => star (wFresh x)) haf habf hs_conj hsm_conj
      refine ⟨τ_p, deg_p, hτ_p, fun data => ?_⟩
      obtain ⟨C_p, U_p, hC, hU, hb⟩ := hp data
      exact ⟨C_p, U_p, hC, hU, fun _ => hb⟩
    · exact ⟨D_dual.t, 0, D_dual.t_pos, fun _ => ⟨1, 2, zero_lt_one, one_lt_two, fun h => (hh h).elim⟩⟩
  obtain ⟨τ_prev, deg_p, hτ_prev_pos, hdel_p⟩ := hprev_opt
  obtain ⟨J_ns, hns_all⟩ := dual_no_slot_branch_bound F_dual wFresh haf habf hBw0 hs_w hBw D.N
  obtain ⟨τ_dual, J_c3, hτ_pos, hτ_le, hτ_prev_le, hc3_all⟩ :=
    dual_case3_bin_bound_step S hS hβ51 D D_dual h2000_eps h2000_e hfine_dual emb hemb F_dual
      wFresh haf habf hBw0 hs_w hBw hτ_prev_pos n_bins
  obtain ⟨J_c2, hc2_all⟩ :=
    dual_case2_bin_bound_step S hS D D_dual emb hemb F_dual hm_prev wFresh haf habf hBw0 hs_w hBw
      deg_p hτ_prev_pos hdel_p hτ_pos hτ_le hτ_prev_le n_bins
  let J_sf : ℕ := max J_ns (max J_c2 J_c3)
  refine ⟨τ_dual, J_sf, hτ_pos, hτ_le, ?_⟩
  intro data
  obtain ⟨C_ns, U_ns, hC_ns, hU_ns1, hns⟩ := hns_all data
  obtain ⟨C_c2, U_c2, hC_c2, _hU_c2_1, hc2⟩ := hc2_all data
  obtain ⟨C_c3, U_c3, hC_c3, _hU_c3_1, hc3⟩ := hc3_all data
  have hT_ev : ∀ᶠ Z : ℝ in atTop, 2 < Z ^ τ_dual :=
    (tendsto_rpow_atTop hτ_pos).eventually (eventually_gt_atTop 2)
  obtain ⟨Z_T, hZ_T⟩ := eventually_atTop.mp hT_ev
  let U_sf : ℝ := max (max U_ns U_c2) (max U_c3 (max 2 Z_T))
  have hU_sf1 : 1 < U_sf := lt_of_lt_of_le hU_ns1 ((le_max_left _ _).trans (le_max_left _ _))
  let N_grid : ℝ := ((n_bins * (n_bins + 1) : ℕ) : ℝ)
  let C_sf : ℝ := C_ns + N_grid * (C_c2 + C_c3) + 1
  refine ⟨C_sf, U_sf, by dsimp only [C_sf, N_grid]; positivity, hU_sf1, ?_⟩
  intro U hU d_outer r θ ell z_Jv x6 V₀ z_J z_coll X'
    hd_lo_S hd_hi hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ0 hzc0
    u_sel H_th z_rem_th H_free r_unm z_T_cap hHf_lo_t hX' hX'_le T' hzT_le Z_dual
    S_free hS_norm ζ hζ_re hζ_im s
  have hd_lo : 8 / 25 ≤ d_outer := hS.d_lo_bounds.1.trans hd_lo_S
  have hU1 : 1 < U := hU_sf1.trans_le hU
  have hU_pos : 0 < U := zero_lt_one.trans hU1
  have hd_pos : 0 < d_outer := by linarith only [hd_lo]
  have ht_pos := D_dual.t_pos
  have ht_small := D_dual.t_small
  have he_pos := D_dual.e_pos
  have hHf_hi : H_free ≤ 1 := by
    have hw0 : 0 ≤ S.width r := (hS.interval_bounds hr0 hr1).1
    have hsc1 : S.dualScale r ≤ 1 := by unfold StageStepSpec.dualScale; linarith only [hw0]
    have hHth1 : H_th ≤ 1 := by dsimp only [H_th]; nlinarith only [hθ0, hθ1, hsc1]
    dsimp only [H_free]; linarith only [hHth1, hell0, hx6]
  have hrunm1 : r_unm ≤ 1 := by
    have hr_457 : r ≤ 457 / 625 := hr1.trans hS.r_bounds.2.2
    dsimp only [r_unm]; linarith only [hr_457, hV0, hJv, hell0, hzc0]
  let z_T_act : ℝ := ∑ j ∈ T', D.ell j / d_outer
  have hzT_act0 : 0 ≤ z_T_act :=
    Finset.sum_nonneg (fun j _ => div_nonneg (D.slots_bounds j).1.le hd_pos.le)
  let z_J' : ℝ := z_J + (z_T_cap - z_T_act)
  have hzJ'0 : 0 ≤ z_J' := add_nonneg hzJ0 (sub_nonneg.mpr hzT_le)
  have hzT'_eq : z_rem_th - z_Jv - z_J' - z_coll = z_T_act := by
    dsimp only [z_J', z_T_cap]; ring
  have hZ1_slot : ∀ j ∈ T', 1 ≤ U ^ (D.ell j / d_outer) :=
    fun j _ => Real.one_le_rpow hU1.le (div_nonneg (D.slots_bounds j).1.le hd_pos.le)
  have hZ_prod : (∏ j ∈ T', U ^ (D.ell j / d_outer)) ≤ U ^ z_T_act :=
    (Real.rpow_sum_of_pos hU_pos _ _).symm.le
  have hcard_T' : T'.card ≤ D.N := (Finset.card_le_univ T').trans_eq (Fintype.card_fin D.N)
  have habs_s := abs_nonneg s
  have h1s_ns : (1 + |s|) ^ (2 * J_ns) ≤ (1 + |s|) ^ (2 * J_sf) :=
    pow_le_pow_right₀ (by linarith only [habs_s]) (by dsimp only [J_sf]; omega)
  have h1s_c2 : (1 + |s|) ^ (2 * J_c2) ≤ (1 + |s|) ^ (2 * J_sf) :=
    pow_le_pow_right₀ (by linarith only [habs_s]) (by dsimp only [J_sf]; omega)
  have h1s_c3 : (1 + |s|) ^ (2 * J_c3) ≤ (1 + |s|) ^ (2 * J_sf) :=
    pow_le_pow_right₀ (by linarith only [habs_s]) (by dsimp only [J_sf]; omega)
  have hm_err_nn : 0 ≤ (m_prev + 6) * D_dual.t :=
    mul_nonneg (by linarith only [hm_prev]) ht_pos.le
  have hns_wrap : ∀ (R_sub : Finset FreeRow) (H_sub : ℝ),
      0 ≤ H_sub → H_sub ≤ 1 →
      (H_sub ≤ 5 / 100 ∨ (H_sub = H_free ∧ H_free ≤ max (1 / 10) (r_unm + 10 * D_dual.t))) →
      (∀ u ∈ R_sub, rowNorm u ≤ U ^ H_sub) →
      (∑ u ∈ R_sub,
        ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
            (childLogTest wFresh s) X' 0 0 *
          ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
            F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
      C_ns * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) * (1 + |s|) ^ (2 * J_sf) := by
    intro R_sub H_sub hHs0 hHs1 hbr hR_norm
    have hb := hns U (((le_max_left _ _).trans (le_max_left _ _)).trans hU)
      T' hcard_T' (fun j => U ^ (D.ell j / d_outer)) hzT_act0 hZ1_slot hZ_prod
      hHs0 hHs1 hrunm1 hX' hX'_le ζ (by rw [hζ_re]; norm_num) R_sub hR_norm s
    have hexp := hS.low_or_small_H_exponent hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv
      hx6 hV0 hzJ'0 hzc0 ht_pos.le (ht_small.trans (by norm_num))
      (show 0 ≤ z_rem_th - z_Jv - z_J' - z_coll by rw [hzT'_eq]; exact hzT_act0)
      hHs0 hHf_lo_t hbr
    rw [hzT'_eq] at hexp
    have hexp_le : max H_sub ((H_sub + 5 * max 0 r_unm) / 6) + z_T_act + 1 / 100 ≤
        1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t := by
      dsimp only [u_sel, H_free, H_th, r_unm, z_rem_th] at hexp ⊢
      linarith only [hexp, hm_err_nn]
    exact hb.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_le) hC_ns.le)
      h1s_ns (by positivity) (mul_nonneg hC_ns.le (Real.rpow_nonneg hU_pos.le _)))
  have hCns_le : C_ns ≤ C_sf := by
    have hnn : 0 ≤ N_grid * (C_c2 + C_c3) :=
      mul_nonneg (by dsimp only [N_grid]; positivity) (by linarith only [hC_c2, hC_c3])
    dsimp only [C_sf]; linarith only [hnn]
  by_cases hsmall_Hf : H_free ≤ max (1 / 10) (r_unm + 10 * D_dual.t)
  · by_cases hHf_nonpos : H_free ≤ 0
    · have hmax0 : max 0 H_free = 0 := max_eq_left hHf_nonpos
      have hb := hns_wrap S_free 0 le_rfl zero_le_one (Or.inl (by norm_num))
        (fun u hu => hmax0 ▸ hS_norm u hu)
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCns_le (Real.rpow_nonneg hU_pos.le _))
        (by positivity))
    · have hHf_pos : 0 < H_free := not_le.mp hHf_nonpos
      have hmaxH : max 0 H_free = H_free := max_eq_right hHf_pos.le
      have hb := hns_wrap S_free H_free hHf_pos.le hHf_hi (Or.inr ⟨rfl, hsmall_Hf⟩)
        (fun u hu => hmaxH ▸ hS_norm u hu)
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCns_le (Real.rpow_nonneg hU_pos.le _))
        (by positivity))
  · have hHf_gt : max (1 / 10) (r_unm + 10 * D_dual.t) < H_free := not_le.mp hsmall_Hf
    have hHf_lo10 : 1 / 10 < H_free := (le_max_left _ _).trans_lt hHf_gt
    have hHf_lo5 : 5 / 100 ≤ H_free := by linarith only [hHf_lo10]
    have hmaxH : max 0 H_free = H_free := max_eq_right (by linarith only [hHf_lo10])
    let S_low := S_free.filter (fun u => rowNorm u < Z_dual ^ (1 / 100 : ℝ))
    let S_high := S_free.filter (fun u => Z_dual ^ (1 / 100 : ℝ) ≤ rowNorm u)
    have hsplit_S : ∀ f : FreeRow → ℝ,
        (∑ u ∈ S_free, f u) = (∑ u ∈ S_low, f u) + (∑ u ∈ S_high, f u) := by
      intro f; dsimp only [S_low, S_high]
      have h := Finset.sum_filter_add_sum_filter_not S_free (fun u => rowNorm u < Z_dual ^ (1 / 100 : ℝ)) f
      simp only [not_lt] at h; exact h.symm
    have hlow_norm : ∀ u ∈ S_low, rowNorm u ≤ U ^ (5 / 100 : ℝ) := by
      intro u hu
      have hlt : rowNorm u < Z_dual ^ (1 / 100 : ℝ) := (Finset.mem_filter.mp hu).2
      have hZd_100 : Z_dual ^ (1 / 100 : ℝ) ≤ U ^ (5 / 100 : ℝ) := by
        dsimp only [Z_dual]; rw [← Real.rpow_mul hU_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le hU1.le
        rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith only [hd_lo]
      exact hlt.le.trans hZd_100
    have hlow_bound := hns_wrap S_low (5 / 100) (by norm_num) (by norm_num) (Or.inl le_rfl) hlow_norm
    let T_dual := Z_dual ^ τ_dual
    have hexp_Zd : 1 ≤ 3 / (2 * d_outer) := (one_le_div (by positivity)).mpr (by linarith only [hd_hi])
    have hZd_ge_U : U ≤ Z_dual :=
      (Real.rpow_one U).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_Zd)
    have hT_gt2 : 2 < T_dual :=
      hZ_T Z_dual (((le_max_right 2 Z_T).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (hU.trans hZd_ge_U))
    let fam (u : FreeRow) := sourceDetectorFamily F_dual.S F_dual.exclusions.prime
      (deletedBase data).inverse u (rayCubeFamily F_dual.modulus ⊤ le_top u)
    have hbin_ex : ∀ u : FreeRow, ∃ p : ℕ × ℕ,
        1 ≤ p.1 ∧ p.1 ≤ n_bins ∧ p.2 ≤ n_bins ∧
        let a := 51 / 100 + D_dual.e * (p.2 : ℝ)
        a ≤ 1 ∧
        a ≤ detectorMaximum (fam u) (3 * (p.1 : ℝ) * T_dual) ∧
        detectorMaximum (fam u) (3 * (p.1 + 1 : ℕ) * T_dual) < a + 2 * D_dual.e := by
      intro u
      obtain ⟨i_b, k_b, hi1, hi2, ha1, halo, _, hnext_b, _, _⟩ :=
        ProbeHighRowFamily.exists_detector_buffered_bin (fam u) T_dual D_dual.e
          hT_gt2 he_pos n_bins hn_bins_pos hn_bins_width
      have hk_le : k_b ≤ n_bins := by
        have h1 : D_dual.e * (k_b : ℝ) ≤ 49 / 100 := by linarith only [ha1]
        have h2 : D_dual.e * (k_b : ℝ) ≤ D_dual.e * (n_bins : ℝ) := by linarith only [h1, hn_bins_width]
        have h3 : (k_b : ℝ) ≤ (n_bins : ℝ) := le_of_mul_le_mul_left h2 he_pos
        exact_mod_cast h3
      exact ⟨(i_b, k_b), hi1, hi2, hk_le, ha1, halo, hnext_b⟩
    let pick : FreeRow → ℕ × ℕ := fun u => Classical.choose (hbin_ex u)
    have hpick : ∀ u : FreeRow,
        1 ≤ (pick u).1 ∧ (pick u).1 ≤ n_bins ∧ (pick u).2 ≤ n_bins ∧
        51 / 100 + D_dual.e * ((pick u).2 : ℝ) ≤ 1 ∧
        51 / 100 + D_dual.e * ((pick u).2 : ℝ) ≤ detectorMaximum (fam u) (3 * ((pick u).1 : ℝ) * T_dual) ∧
        detectorMaximum (fam u) (3 * ((pick u).1 + 1 : ℕ) * T_dual) <
          (51 / 100 + D_dual.e * ((pick u).2 : ℝ)) + 2 * D_dual.e :=
      fun u => Classical.choose_spec (hbin_ex u)
    let grid_set : Finset (ℕ × ℕ) := Finset.Icc 1 n_bins ×ˢ Finset.Iic n_bins
    have hcard_grid : (grid_set.card : ℝ) = N_grid := by
      dsimp only [grid_set, N_grid]
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Iic]
      rw [Nat.add_sub_cancel _ _]
    have hmaps_grid : ∀ u ∈ S_high, pick u ∈ grid_set := by
      intro u _
      obtain ⟨hi1, hi2, hk, _⟩ := hpick u
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, Finset.mem_Iic.mpr hk⟩
    have hC23_pos : 0 < C_c2 + C_c3 := by linarith only [hC_c2, hC_c3]
    have hcell_bound : ∀ ik ∈ grid_set,
        let rows_ik := S_high.filter (fun u => pick u = ik)
        (∑ u ∈ rows_ik,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
              (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
        (C_c2 + C_c3) * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
          (1 + |s|) ^ (2 * J_sf) := by
      intro ik _hik rows_ik
      by_cases hne_ik : rows_ik.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne_ik
        have hu₀_eq : pick u₀ = ik := (Finset.mem_filter.mp hu₀).2
        obtain ⟨hi1, hi2, _, ha1, _, _⟩ := hpick u₀
        rw [hu₀_eq] at hi1 hi2 ha1
        let a_ik : ℝ := 51 / 100 + D_dual.e * (ik.2 : ℝ)
        have ha_lo_ik : 51 / 100 ≤ a_ik := by
          have hnn := mul_nonneg he_pos.le (Nat.cast_nonneg ik.2)
          dsimp only [a_ik]; linarith only [hnn]
        have ha_78 : a_ik ≤ 7 / 8 := by
          have hlo0 := (hpick u₀).2.2.2.2.1
          rw [hu₀_eq] at hlo0
          exact hlo0.trans (detectorMaximum_le_seven_eighths (fam u₀) _)
        have hν_34 : 2 * a_ik - 1 ≤ 3 / 4 := by linarith only [ha_78]
        have hrows_ik_norm : ∀ u ∈ rows_ik, Z_dual ^ (1 / 100 : ℝ) ≤ rowNorm u ∧ rowNorm u ≤ U ^ H_free := by
          intro u hu
          have hu_hi := (Finset.mem_filter.mp hu).1
          exact ⟨(Finset.mem_filter.mp hu_hi).2, hmaxH ▸ hS_norm u (Finset.mem_filter.mp hu_hi).1⟩
        have hrows_ik_next : ∀ u ∈ rows_ik,
            detectorMaximum (fam u) (3 * (ik.1 + 1 : ℕ) * T_dual) < a_ik + 2 * D_dual.e := by
          intro u hu
          have hp_eq : pick u = ik := (Finset.mem_filter.mp hu).2
          have hn := (hpick u).2.2.2.2.2
          rwa [hp_eq] at hn
        have hrows_ik_curr : ∀ u ∈ rows_ik,
            a_ik ≤ detectorMaximum (fam u) ((3 * ik.1 : ℕ) * T_dual) := by
          intro u hu
          have hp_eq : pick u = ik := (Finset.mem_filter.mp hu).2
          have hc := (hpick u).2.2.2.2.1
          rw [hp_eq] at hc
          have hcast : 3 * (ik.1 : ℝ) * T_dual = ((3 * ik.1 : ℕ) : ℝ) * T_dual := by push_cast; ring
          rwa [hcast] at hc
        by_cases hc2_cond : 2 * a_ik - 1 ≤ S.nu_lo ∨ θ * S.jCap r ≤ z_J' + z_coll
        · have hcase_ik : 2 * a_ik - 1 ≤ S.nu_lo ∨
              (2 * a_ik - 1 ≤ 3 / 4 ∧ θ * S.jCap r ≤ z_J' + z_coll) :=
            hc2_cond.imp id (fun h => ⟨hν_34, h⟩)
          have hb2 := hc2 U (((le_max_right _ _).trans (le_max_left _ _)).trans hU)
            hd_lo_S hd_hi hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ'0 hzc0
            hHf_gt hHf_hi hX' hX'_le T'
            (show (∑ j ∈ T', D.ell j / d_outer) ≤ z_rem_th - z_Jv - z_J' - z_coll from hzT'_eq.symm.le)
            hi1 hi2 ha_lo_ik ha1 hcase_ik
            rows_ik hrows_ik_norm hrows_ik_next ζ hζ_re hζ_im s
          exact hb2.trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (by linarith only [hC_c3]) (Real.rpow_nonneg hU_pos.le _))
            h1s_c2 (by positivity) (mul_nonneg hC23_pos.le (Real.rpow_nonneg hU_pos.le _)))
        · have hc2_not := not_or.mp hc2_cond
          have hν_gt : S.nu_lo < 2 * a_ik - 1 := not_le.mp hc2_not.1
          have hzJ_lt : z_J' + z_coll < θ * S.jCap r := not_le.mp hc2_not.2
          have hb3 := hc3 U (((le_max_left _ _).trans (le_max_right _ _)).trans hU)
            hd_lo_S hd_hi hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 hJv hx6 hV0 hzJ'0 hzc0
            hHf_lo5 hHf_hi hrunm1 hX' hX'_le hzJ_lt.le T'
            (show (1 - θ) * S.prevLine r + θ * S.remWidth r - z_Jv - z_J' - z_coll =
              ∑ j ∈ T', D.ell j / d_outer from hzT'_eq)
            hi1 hi2 hν_gt.le hν_34 rows_ik hrows_ik_norm hrows_ik_next hrows_ik_curr
            ζ hζ_re hζ_im s
          have hexp_up : 1 - 3 * ell - 5 * u_sel - x6 ≤
              1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t := by
            linarith only [hm_err_nn]
          exact hb3.trans (mul_le_mul
            (mul_le_mul (by linarith only [hC_c2]) (Real.rpow_le_rpow_of_exponent_le hU1.le hexp_up)
              (Real.rpow_nonneg hU_pos.le _) hC23_pos.le)
            h1s_c3 (by positivity) (mul_nonneg hC23_pos.le (Real.rpow_nonneg hU_pos.le _)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_ik, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg hC23_pos.le (Real.rpow_nonneg hU_pos.le _)) (by positivity)
    have hhigh_sum :
        (∑ u ∈ S_high,
          ‖HeckeDyadic.polynomial (targetRow (deletedBase data).inverse u) true
              (childLogTest wFresh s) X' 0 0 *
            ∏ j ∈ T', HeckePrimeRow.canonicalPrimeAmplitude F_dual.modulus ⊤ u.val
              F_dual.W 2 (U ^ (D.ell j / d_outer)) ζ‖ ^ 2) ≤
        N_grid * (C_c2 + C_c3) * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
          (1 + |s|) ^ (2 * J_sf) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_grid]
      calc _ ≤ ∑ _ik ∈ grid_set,
              ((C_c2 + C_c3) * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
                (1 + |s|) ^ (2 * J_sf)) :=
            Finset.sum_le_sum hcell_bound
        _ = (grid_set.card : ℝ) *
              ((C_c2 + C_c3) * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
                (1 + |s|) ^ (2 * J_sf)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hcard_grid]; ring
    rw [hsplit_S]
    calc _ ≤ C_ns * U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
              (1 + |s|) ^ (2 * J_sf) +
            N_grid * (C_c2 + C_c3) *
              U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
              (1 + |s|) ^ (2 * J_sf) := add_le_add hlow_bound hhigh_sum
      _ = (C_ns + N_grid * (C_c2 + C_c3)) *
            U ^ (1 - 3 * ell - 5 * u_sel - x6 + (m_prev + 6) * D_dual.t) *
            (1 + |s|) ^ (2 * J_sf) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C_sf]; linarith only []) (Real.rpow_nonneg hU_pos.le _))
          (by positivity)

end Stage2ParentPoissonEnergy

end GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein
