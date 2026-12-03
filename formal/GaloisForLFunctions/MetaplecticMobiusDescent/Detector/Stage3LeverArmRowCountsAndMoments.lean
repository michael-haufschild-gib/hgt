import GaloisForLFunctions.MetaplecticMobiusDescent.Hecke.Stage3LeverArmBudgetCertificates
import GaloisForLFunctions.MetaplecticMobiusDescent.Hecke.Stage2DetectorRowCounts
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage2DualRowMoments

/-!
# Stage-3 Lever-Arm Detector Row Counts and Combined Dual-Row Moment Supply

Combines the three-stage lever-arm complete-factor `StageStepSpec` chain (`stageSpec3A`,
`stageSpec3B`, `stageSpec3C`) with `Stage2CoreColumnEnergy.envCoreColumnEnergy_step` and
`Stage2DualRowMoments.deleted_source_energy_of_envCore` across the nested critical boxes
`B₃' ⊂ B₂' ⊂ B₁'`:

* Stage 3A (`B₁' = B₁a' ∪ B₁b'`):
  `∑ s ∈ selected, F.widths s < 8498 / 15625 - (14 / 25) * F.r` on `69 / 100 ≤ F.r ≤ 457 / 625`.
* Stage 3B (`B₂' = [69/200, 401/1000] × [12/25, 1/2]`):
  `∑ s ∈ selected, F.widths s < 2252051 / 4000000 - (9383 / 16000) * F.r` on `87 / 125 ≤ F.r ≤ 181 / 250`.
* Stage 3C (`B₃' = [46/125, 99/250] × [99/200, 1/2]`):
  `∑ s ∈ selected, F.widths s < 11493211 / 20000000 - (48211 / 80000) * F.r` on `141 / 200 ≤ F.r ≤ 719 / 1000`.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped BigOperators Classical Topology ContDiff SchwartzMap ComplexConjugate

namespace GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein

open Eisenstein CubicJacobi CubicRamified CompletedGauss CanonicalRowCompletion SchwartzPlanePoisson
open GaloisForLFunctions.FamilyContinuationTheory

namespace HeckeDetectorRowCount

lemma inverseExponent_join_s0_3A (δ x : ℝ) :
    inverseExponent δ x (457 / 625) =
      inverseExponent_line (8498 / 15625) (14 / 25) δ x (457 / 625) := by
  unfold inverseExponent inverseExponent_line; ring

lemma inverseExponent_join_3A_3B (δ x : ℝ) :
    inverseExponent_line (8498 / 15625) (14 / 25) δ x (181 / 250) =
      inverseExponent_line (2252051 / 4000000) (9383 / 16000) δ x (181 / 250) := by
  unfold inverseExponent_line; ring

lemma inverseExponent_join_3B_3C (δ x : ℝ) :
    inverseExponent_line (2252051 / 4000000) (9383 / 16000) δ x (719 / 1000) =
      inverseExponent_line (11493211 / 20000000) (48211 / 80000) δ x (719 / 1000) := by
  unfold inverseExponent_line; ring

end HeckeDetectorRowCount

namespace HeckeDetectorAdaptiveCutoff
open HeckeDetectorRowCount

/-- Three-stage lever-arm adaptive witness cutoff matching `Budget.rowCountStage3`. -/
def cutoffStage3 (δ q : ℝ) : ℝ :=
  if δ ≤ 5 / 6 then
    let x := min (1 / 2) (max 0 (q / δ))
    if Budget.inBoxB3' δ x then Budget.balancedCutoff_B3' δ x
    else if Budget.inBoxB2' δ x then Budget.balancedCutoff_B2' δ x
    else if Budget.inBoxB1' δ x then Budget.balancedCutoff_B1' δ x
    else cutoff δ q
  else 3 / 2

theorem cutoffStage3_bounds (δ q : ℝ) (hδ : 0 ≤ δ) :
    1 ≤ cutoffStage3 δ q ∧ cutoffStage3 δ q ≤ 3 / 2 := by
  unfold cutoffStage3
  dsimp only
  split_ifs with hd hB3 hB2 hB1
  · rcases hB3 with ⟨hd0, hd1, hx0, hx1⟩
    exact Budget.balancedCutoff_line_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hx1
  · rcases hB2 with ⟨hd0, hd1, hx0, hx1⟩
    exact Budget.balancedCutoff_line_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hx1
  · obtain ⟨hd0, hd1, hx0, hx1⟩ := Budget.inBoxB1'_bounds hB1
    exact Budget.balancedCutoff_line_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hx1
  · exact cutoff_bounds δ q hδ
  · norm_num

theorem cutoffStage3_eq_inBoxB3' (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : Budget.inBoxB3' δ (q / δ)) :
    cutoffStage3 δ q = Budget.balancedCutoff_B3' δ (q / δ) := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage3, if_pos hd, max_eq_right hx, min_eq_right hx', if_pos hB3]

theorem cutoffStage3_eq_inBoxB2' (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : ¬ Budget.inBoxB3' δ (q / δ))
    (hB2 : Budget.inBoxB2' δ (q / δ)) :
    cutoffStage3 δ q = Budget.balancedCutoff_B2' δ (q / δ) := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage3, if_pos hd, max_eq_right hx, min_eq_right hx', if_neg hB3, if_pos hB2]

theorem cutoffStage3_eq_inBoxB1' (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : ¬ Budget.inBoxB3' δ (q / δ))
    (hB2 : ¬ Budget.inBoxB2' δ (q / δ)) (hB1 : Budget.inBoxB1' δ (q / δ)) :
    cutoffStage3 δ q = Budget.balancedCutoff_B1' δ (q / δ) := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage3, if_pos hd, max_eq_right hx, min_eq_right hx',
    if_neg hB3, if_neg hB2, if_pos hB1]

theorem cutoffStage3_eq_outBoxB1' (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : ¬ Budget.inBoxB3' δ (q / δ))
    (hB2 : ¬ Budget.inBoxB2' δ (q / δ)) (hB1 : ¬ Budget.inBoxB1' δ (q / δ)) :
    cutoffStage3 δ q = cutoff δ q := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage3, if_pos hd, max_eq_right hx, min_eq_right hx',
    if_neg hB3, if_neg hB2, if_neg hB1]

theorem cutoffStage3_eq_high (δ q : ℝ) (hδ : 5 / 6 < δ) : cutoffStage3 δ q = 3 / 2 := by
  simp only [cutoffStage3, if_neg (not_le_of_gt hδ)]

end HeckeDetectorAdaptiveCutoff

namespace HeckeDetectorRawFiber
open HeckeFamily HeckeDyadic HeckeInverseAmplification HeckeDetectorWitnessRows
open HeckeDetectorSupportedWitness HeckeDetectorPlainFiberCount HeckeDetectorRowwisePolynomial
open HeckeDetectorDyadicProfiles HeckeDetectorCoefficientTransfer

variable {M : Ideal O} {H : Subgroup (O ⧸ M)ˣ} {Label Slot : Type*}
  {U a ε tstar T allowance : ℝ} {i : ℕ}

/-- The standard `Moments` bundle augmented with the three-stage lever-arm complete-factor
inverse-marked bounds on `[69/100, 457/625]`, `[87/125, 181/250]`, and `[141/200, 719/1000]`. -/
structure MomentsStage3 (F : Fiber M H Label Slot U a ε tstar T allowance i)
    (Δ c κ C height εm : ℝ) : Prop where
  base : Moments F Δ c κ C height εm
  inverse_marked_s1 : 69 / 100 ≤ F.r → F.r ≤ 457 / 625 →
    ∀ selected : Finset Slot, selected ⊆ F.slots →
    (∑ s ∈ selected, F.widths s) < 8498 / 15625 - (14 / 25) * F.r →
    ∀ n : ℕ, n ≤ 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-height) height,
      ∑ u ∈ F.rows, ‖polynomial (F.family u F.label) true ((logProfile^[n]) F.inverseProfile)
        (U ^ F.r) s t * F.physicalProduct selected u‖ ^ 2 ≤ C * U ^ (1 + εm)
  inverse_marked_s2 : 87 / 125 ≤ F.r → F.r ≤ 181 / 250 →
    ∀ selected : Finset Slot, selected ⊆ F.slots →
    (∑ s ∈ selected, F.widths s) < 2252051 / 4000000 - (9383 / 16000) * F.r →
    ∀ n : ℕ, n ≤ 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-height) height,
      ∑ u ∈ F.rows, ‖polynomial (F.family u F.label) true ((logProfile^[n]) F.inverseProfile)
        (U ^ F.r) s t * F.physicalProduct selected u‖ ^ 2 ≤ C * U ^ (1 + εm)
  inverse_marked_s3 : 141 / 200 ≤ F.r → F.r ≤ 719 / 1000 →
    ∀ selected : Finset Slot, selected ⊆ F.slots →
    (∑ s ∈ selected, F.widths s) < 11493211 / 20000000 - (48211 / 80000) * F.r →
    ∀ n : ℕ, n ≤ 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-height) height,
      ∑ u ∈ F.rows, ‖polynomial (F.family u F.label) true ((logProfile^[n]) F.inverseProfile)
        (U ^ F.r) s t * F.physicalProduct selected u‖ ^ 2 ≤ C * U ^ (1 + εm)

end HeckeDetectorRawFiber

namespace HeckeDetectorCountFromMoments
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBranchBudget
open HeckeDetectorRowCount HeckeDetectorBatch

private lemma balancedRowCount_eq_rowCount_stage3 {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 5 / 6)
    (hx : x ≤ 1 / 2) :
    Endpoint.balancedRowCount δ (1 / 2 - x) = Budget.rowCount δ x := by
  have hJ := Budget.rowJ_pos (δ := δ) (x := x) hδ0 hδ hx
  have hJ0 : 0 < Budget.rowJ δ x := by linarith
  have hden : Endpoint.balanceDenominator δ (1 / 2 - x) = Budget.rowJ δ x := by
    unfold Endpoint.balanceDenominator Endpoint.denominator Endpoint.primeWeight
      Budget.rowJ Budget.rowD Budget.rowP
    ring
  unfold Endpoint.balancedRowCount Endpoint.balancedCutoff Budget.rowCount
  rw [hden]
  unfold Endpoint.primeWeight Budget.rowP
  field_simp [hJ0.ne']
  ring

private lemma segment_inverse_bound_stage3
    {N C U g0 g1 δ x r loss ν : ℝ}
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hδcap : δ ≤ 5 / 6)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hν : 0 ≤ ν)
    (hI0 : N ≤ C * U ^ (1 - δ * r + loss))
    (hI_seg : ν < g0 - g1 * r → N ≤ C * U ^ (inverseExponent_line g0 g1 δ x r + loss)) :
    N ≤ C * U ^ (inverseExponent_line g0 g1 δ x r + loss + 6 * ν) := by
  by_cases hcap : g0 - g1 * r ≤ ν
  · apply hI0.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU ?_) hC)
    have hq2 : 2 * (δ * x) ≤ 1 := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hx')]
    have h1 : 1 - δ * r ≤ inverseExponent_line g0 g1 δ x r + 2 * (δ * x) * ν := by
      unfold inverseExponent_line
      have : 2 * (δ * x) * (g0 - g1 * r) ≤ 2 * (δ * x) * ν :=
        mul_le_mul_of_nonneg_left hcap (mul_nonneg (by norm_num) (mul_nonneg hδ hx))
      linarith
    have hv : 2 * (δ * x) * ν ≤ 6 * ν := by nlinarith
    linarith
  · exact (hI_seg (lt_of_not_ge hcap)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) hC)

private theorem count_bound_of_line_branches_stage3
    (g0 g1 N C U δ x Δ t r m loss ν γ : ℝ)
    (hg0_lo : 1 / 2 ≤ g0) (hg0_hi : g0 ≤ 3 / 5)
    (hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20) (hge : g0 ≤ g1)
    (hgap : 4 * g1 / 3 + 4 / 27 ≤ 2 * g0)
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hδ9 : δ ≤ 9 / 20)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (ht_eq : t = Budget.balancedCutoff_line g0 g1 δ x)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1 / 8) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hleft : t - r - γ ≤ m) (hright : r ≤ t + γ)
    (hI0 : N ≤ C * U ^ (max 1 ((1 + 5 * r) / 6) - δ * r + loss))
    (hP0 : N ≤ C * U ^ (1 - 2 * δ * m + loss))
    (hI_above : r < 1 → Budget.crossing_line g0 g1 x t ≤ r →
      N ≤ C * U ^ (shortExponent_line g0 g1 δ x t + loss + 6 * ν))
    (hP : r ≤ Budget.crossing_line g0 g1 x t → m < 1 / 2 → ν < (1 - 2 * m) / (9 / 2 + 12 * Δ) →
      N ≤ C * U ^ (1 - 2 * δ * m - 2 * (δ * x) * (1 - 2 * m) / (9 / 2 + 12 * Δ) + loss)) :
    N ≤ C * U ^ (Budget.rowCount_line g0 g1 δ x + loss + Δ / 4 + 5 * γ + 6 * ν) := by
  have hδcap : δ ≤ 5 / 6 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have ht_bds : 1 ≤ t ∧ t ≤ 3 / 2 :=
    ht_eq ▸ Budget.balancedCutoff_line_bounds hg0_lo hg0_hi hg1_lo hg1_hi hge hδ hδ9 hx hx'
  have hid_bal : max (shortExponent_line g0 g1 δ x t) (longExponent δ t) =
      Budget.rowCount_line g0 g1 δ x :=
    ht_eq ▸ balanced_count_identity_line hg0_lo hg0_hi hg1_lo hg1_hi hδ hδcap hx hx'
  have hshort_le : shortExponent_line g0 g1 δ x t ≤ Budget.rowCount_line g0 g1 δ x :=
    hid_bal ▸ le_max_left _ _
  have hlong_le : longExponent δ t ≤ Budget.rowCount_line g0 g1 δ x :=
    hid_bal ▸ le_max_right _ _
  have hbase_le : 1 - δ ≤ Budget.rowCount_line g0 g1 δ x :=
    rowCount_line_ge_base hg0_lo hg0_hi hg1_lo hg1_hi hge hδ hδcap hx hx'
  have hcross := crossing_line_sub_bounds hg0_lo hg0_hi hg1_lo hg1_hi hgap hx hx' ht_bds.1 ht_bds.2
  have promote (p : ℝ) (hb : N ≤ C * U ^ p)
      (hpq : p ≤ Budget.rowCount_line g0 g1 δ x + loss + Δ / 4 + 5 * γ + 6 * ν) :
      N ≤ C * U ^ (Budget.rowCount_line g0 g1 δ x + loss + Δ / 4 + 5 * γ + 6 * ν) :=
    hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU hpq) hC)
  by_cases hr1 : 1 ≤ r
  · rw [max_eq_right (show 1 ≤ (1 + 5 * r) / 6 by linarith)] at hI0
    apply promote _ hI0
    have hl := long_count_bound hδcap hγ hright
    have hcγ : (5 / 6 - δ) * γ ≤ γ := by nlinarith [mul_nonneg hδ hγ]
    linarith
  have hr1' : r < 1 := lt_of_not_ge hr1
  by_cases hrc : Budget.crossing_line g0 g1 x t ≤ r
  · apply promote _ (hI_above hr1' hrc)
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hΔ]
  · have hrc' : r ≤ Budget.crossing_line g0 g1 x t := (lt_of_not_ge hrc).le
    by_cases hm : 1 / 2 ≤ m
    · apply promote _ hP0
      have hm' := mul_le_mul_of_nonneg_left hm hδ
      linarith
    · have hm' : m < 1 / 2 := lt_of_not_ge hm
      by_cases hcap : (1 - 2 * m) / (9 / 2 + 12 * Δ) ≤ ν
      · apply promote _ hP0
        have hk0 : 0 < 3 / 4 + 2 * Δ := by linarith
        have hk1 : 3 / 4 + 2 * Δ ≤ 1 := by linarith
        have hz := plain_zero_capacity hδ hk0 hk1 hν
          (show (1 - 2 * m) / (6 * (3 / 4 + 2 * Δ)) ≤ ν by convert hcap using 1; ring)
        have hv : 6 * δ * ν ≤ 6 * ν := by nlinarith [mul_nonneg (sub_nonneg.mpr hδcap) hν]
        linarith
      · apply promote _ (hP hrc' hm' (lt_of_not_ge hcap))
        have hmm : 1 / 3 - γ ≤ m := by linarith
        have hp := plain_capacity_comparison hδ hδ1 hx hx' hΔ hΔ' hmm hm'.le hγ hleft
        have hs := plain_le_shortExponent_line hδ hg1_hi hx hx' hrc'
        linarith

private theorem envelope_chain_bounds_stage3
    {N C U δ x r loss ν : ℝ}
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hδcap : δ ≤ 5 / 6)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hν : 0 ≤ ν)
    (hr1 : r < 1)
    (hI0 : N ≤ C * U ^ (max 1 ((1 + 5 * r) / 6) - δ * r + loss))
    (hI : 23 / 37 ≤ r → r < 1 → ν < (1 - r) / 2 → N ≤ C * U ^ (inverseExponent δ x r + loss))
    (hI_s1 : 69 / 100 ≤ r → r ≤ 457 / 625 → ν < 8498 / 15625 - (14 / 25) * r →
      N ≤ C * U ^ (inverseExponent_line (8498 / 15625) (14 / 25) δ x r + loss))
    (hI_s2 : 87 / 125 ≤ r → r ≤ 181 / 250 → ν < 2252051 / 4000000 - (9383 / 16000) * r →
      N ≤ C * U ^ (inverseExponent_line (2252051 / 4000000) (9383 / 16000) δ x r + loss))
    (hI_s3 : 141 / 200 ≤ r → r ≤ 719 / 1000 → ν < 11493211 / 20000000 - (48211 / 80000) * r →
      N ≤ C * U ^ (inverseExponent_line (11493211 / 20000000) (48211 / 80000) δ x r + loss)) :
    (69 / 100 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (8498 / 15625) (14 / 25) δ x (min r (457 / 625)) +
        loss + 6 * ν)) ∧
    (87 / 125 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (2252051 / 4000000) (9383 / 16000) δ x (min r (181 / 250)) +
        loss + 6 * ν)) ∧
    (141 / 200 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (11493211 / 20000000) (48211 / 80000) δ x (min r (719 / 1000)) +
        loss + 6 * ν)) := by
  have hI0_1 : N ≤ C * U ^ (1 - δ * r + loss) := by
    rwa [max_eq_left (show (1 + 5 * r) / 6 ≤ 1 by linarith only [hr1])] at hI0
  have up {p q : ℝ} (hb : N ≤ C * U ^ p) (hpq : p ≤ q) : N ≤ C * U ^ q :=
    hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU hpq) hC)
  have hEnv1 : 69 / 100 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (8498 / 15625) (14 / 25) δ x (min r (457 / 625)) +
        loss + 6 * ν) := by
    intro hr69
    rcases le_or_gt r (457 / 625) with hr_top | hr_top
    · rw [min_eq_left hr_top]
      exact segment_inverse_bound_stage3 hC hU hδ hδcap hx hx' hν hI0_1 (hI_s1 hr69 hr_top)
    · rw [min_eq_right hr_top.le, ← inverseExponent_join_s0_3A]
      have hm : inverseExponent δ x r ≤ inverseExponent δ x (457 / 625) := by
        have h1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ (by linarith only [hx'])
        have h2 := mul_nonneg h1 (show 0 ≤ r - 457 / 625 by linarith only [hr_top])
        have hid : inverseExponent δ x (457 / 625) - inverseExponent δ x r =
            δ * (1 - x) * (r - 457 / 625) := by unfold inverseExponent; ring
        linarith only [hid, h2]
      by_cases hcap : (1 - r) / 2 ≤ ν
      · apply up hI0_1
        have hz := inverse_zero_capacity hδ hcap
        have hv : 2 * δ * ν ≤ 6 * ν := by
          have := mul_nonneg (show 0 ≤ 3 - δ by linarith only [hδcap]) hν
          linarith only [this, hν]
        have hge : 1 - δ ≤ inverseExponent δ x (457 / 625) := by
          have h1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ (by linarith only [hx'])
          have hid : inverseExponent δ x (457 / 625) - (1 - δ) = (168 / 625 : ℝ) * (δ * (1 - x)) := by
            unfold inverseExponent; ring
          linarith only [hid, h1]
        linarith only [hz, hv, hge]
      · exact up (hI (by linarith only [hr_top]) hr1 (lt_of_not_ge hcap))
          (by linarith only [hm, hν])
  have hEnv2 : 87 / 125 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (2252051 / 4000000) (9383 / 16000) δ x (min r (181 / 250)) +
        loss + 6 * ν) := by
    intro hr87
    rcases le_or_gt r (181 / 250) with hr_top | hr_top
    · rw [min_eq_left hr_top]
      exact segment_inverse_bound_stage3 hC hU hδ hδcap hx hx' hν hI0_1 (hI_s2 hr87 hr_top)
    · rw [min_eq_right hr_top.le, ← inverseExponent_join_3A_3B]
      apply up (hEnv1 (by linarith only [hr87]))
      have hm := inverseExponent_line_anti (g0 := 8498 / 15625) (g1 := 14 / 25)
        hδ (by norm_num) hx hx'
        (show 181 / 250 ≤ min r (457 / 625) by apply le_min hr_top.le; norm_num)
      linarith only [hm]
  have hEnv3 : 141 / 200 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (11493211 / 20000000) (48211 / 80000) δ x (min r (719 / 1000)) +
        loss + 6 * ν) := by
    intro hr141
    rcases le_or_gt r (719 / 1000) with hr_top | hr_top
    · rw [min_eq_left hr_top]
      exact segment_inverse_bound_stage3 hC hU hδ hδcap hx hx' hν hI0_1 (hI_s3 hr141 hr_top)
    · rw [min_eq_right hr_top.le, ← inverseExponent_join_3B_3C]
      apply up (hEnv2 (by linarith only [hr141]))
      have hm := inverseExponent_line_anti (g0 := 2252051 / 4000000) (g1 := 9383 / 16000)
        hδ (by norm_num) hx hx'
        (show 719 / 1000 ≤ min r (181 / 250) by apply le_min hr_top.le; norm_num)
      linarith only [hm]
  exact ⟨hEnv1, hEnv2, hEnv3⟩

private lemma loss_add_eq_stage3 (rc ε εm mesh ν Δ : ℝ) :
    rc + commonLoss ε εm mesh ν + Δ / 4 + 5 * ε + 6 * ν =
      rc + Δ / 4 + 159 * ε + εm + mesh + 7 * ν := by
  unfold commonLoss; ring

theorem count_from_raw_moments_stage3
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    ∃ c κ K₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < κ ∧ 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ ν C height q : ℝ) (i : ℕ),
      1 < U → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → 0 ≤ ε → ε ≤ 1 / 1000 →
      0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      0 ≤ q → q ≤ (2 * a - 1) / 2 →
      ∀ {Label Slot : Type*}
        (F : Fiber M H Label Slot U a ε (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q)
          T allowance i),
      F.q = q →
      MomentsStage3 F Δ c κ C height εm →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (Budget.rowCountStage3 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + F.mesh + 7 * ν) := by
  obtain ⟨c, κ, K₀, hc, hc1, hκ, hK, hamp⟩ :=
    HeckeDetectorNoSlotInverseCount.no_slot_inverse_count
      M H hH S φ hφ hφc hφp hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB 2 εm (by norm_num) hεm
  refine ⟨c, κ, K₀, hc, hc1, hκ, hK, ?_⟩
  filter_upwards [hamp] with U hamp
  intro a ε T allowance Δ ν C height q i hU ha hδcap hε hεsmall hΔ hΔ' hν hC hh hf hq0 hqδ
    Label Slot F hFq moments
  have hδ : 0 < 2 * a - 1 := by linarith only [ha]
  have ha' : 1 / 2 ≤ a := by linarith only [ha]
  have hδ1 : 2 * a - 1 ≤ 1 := by linarith only [hδcap]
  have hx : 0 ≤ q / (2 * a - 1) := div_nonneg hq0 hδ.le
  have hx' : q / (2 * a - 1) ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith only [hqδ])
  have hqx : (2 * a - 1) * (q / (2 * a - 1)) = F.q := by rw [hFq]; field_simp [hδ.ne']
  have ht_bounds := HeckeDetectorAdaptiveCutoff.cutoffStage3_bounds (2 * a - 1) q hδ.le
  have hgeom := F.lengths hU
  have hr0 : 0 ≤ F.r := by linarith only [hgeom.2.2.2.1, ht_bounds.1, hεsmall]
  have hr2 : F.r ≤ 2 := by linarith only [hgeom.2.1, ht_bounds.2, hεsmall]
  have hUp : 0 < U := zero_lt_one.trans hU
  obtain ⟨hconst, hconstP, hconstI, hconstI0⟩ := fiberConstant_bounds C height K₀ hC hh hK
  have promote (C' p q' : ℝ) (hC' : C' ≤ fiberConstant C height K₀)
      (hb : (F.rows.card : ℝ) ≤ C' * U ^ p) (hpq : p ≤ q') :
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ * U ^ q' :=
    hb.trans ((mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hUp.le _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU.le hpq) hconst))
  have hi0 := hamp F.rows F.family a ε
    (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) T allowance i hU ha'
    (fun u => (F.witness u).toWitness) F.label F.left F.right F.fixed_label F.fixed_left
    F.fixed_right hr0 hr2 F.rowData F.reverse C height hC hh hf F.row_norm F.row_coeff
    moments.base.inverse_raw
  have hI0 : (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
      U ^ (max 1 ((1 + 5 * F.r) / 6) - (2 * a - 1) * F.r + commonLoss ε εm F.mesh ν) :=
    promote _ _ _ hconstI0 hi0
      (no_slot_inverse_loss F.r (2 * a - 1) ε εm F.mesh ν hε F.mesh_nonneg hν.le)
  have hp0 := F.plain_unmarked_count moments.base hU (by linarith only [ha]) hC hh hf
  have hP0 : (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
      U ^ (1 - 2 * (2 * a - 1) * F.m + commonLoss ε εm F.mesh ν) :=
    promote _ _ _ hconstP hp0
      (no_slot_plain_loss F.m (2 * a - 1) ε εm F.mesh ν hε hgeom.2.2.1 F.mesh_nonneg hν.le)
  have hI : 23 / 37 ≤ F.r → F.r < 1 → ν < (1 - F.r) / 2 →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent (2 * a - 1) (q / (2 * a - 1)) F.r + commonLoss ε εm F.mesh ν) := by
    intro hr hr1 hv
    obtain ⟨hz, hz', hcap1, hcap2⟩ := inverse_requested_capacity F.r ν hr hr1 hν hv
    have hb := F.inverse_marked_count moments.base hU ha' hC hh hf ((1 - F.r) / 2 - ν)
      hz hz' hcap1 hcap2
    apply promote _ _ _ hconstI hb
    have hl := inverse_marked_loss F.r (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν
      hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hI_s1 : 69 / 100 ≤ F.r → F.r ≤ 457 / 625 → ν < 8498 / 15625 - (14 / 25) * F.r →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent_line (8498 / 15625) (14 / 25) (2 * a - 1) (q / (2 * a - 1)) F.r +
          commonLoss ε εm F.mesh ν) := by
    intro hr0' hr1' hv
    obtain ⟨hz, hz', hcap_sel⟩ :=
      selected_inverse_requested_capacity_line (8498 / 15625) (14 / 25) F.r ν
        (by linarith only [hr0']) hν hv
    have hb := F.line_inverse_marked_count (moments.inverse_marked_s1 hr0' hr1') hU ha' hC hh hf
      ((8498 / 15625 - (14 / 25) * F.r) - ν) hz hz' hcap_sel
    apply promote _ _ _ hconstI hb
    have hl := selected_inverse_marked_loss_line (8498 / 15625) (14 / 25) F.r
      (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hI_s2 : 87 / 125 ≤ F.r → F.r ≤ 181 / 250 → ν < 2252051 / 4000000 - (9383 / 16000) * F.r →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent_line (2252051 / 4000000) (9383 / 16000) (2 * a - 1) (q / (2 * a - 1)) F.r +
          commonLoss ε εm F.mesh ν) := by
    intro hr0' hr1' hv
    obtain ⟨hz, hz', hcap_sel⟩ :=
      selected_inverse_requested_capacity_line (2252051 / 4000000) (9383 / 16000) F.r ν
        (by linarith only [hr0']) hν hv
    have hb := F.line_inverse_marked_count (moments.inverse_marked_s2 hr0' hr1') hU ha' hC hh hf
      ((2252051 / 4000000 - (9383 / 16000) * F.r) - ν) hz hz' hcap_sel
    apply promote _ _ _ hconstI hb
    have hl := selected_inverse_marked_loss_line (2252051 / 4000000) (9383 / 16000) F.r
      (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hI_s3 : 141 / 200 ≤ F.r → F.r ≤ 719 / 1000 → ν < 11493211 / 20000000 - (48211 / 80000) * F.r →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent_line (11493211 / 20000000) (48211 / 80000) (2 * a - 1) (q / (2 * a - 1)) F.r +
          commonLoss ε εm F.mesh ν) := by
    intro hr0' hr1' hv
    obtain ⟨hz, hz', hcap_sel⟩ :=
      selected_inverse_requested_capacity_line (11493211 / 20000000) (48211 / 80000) F.r ν
        (by linarith only [hr0']) hν hv
    have hb := F.line_inverse_marked_count (moments.inverse_marked_s3 hr0' hr1') hU ha' hC hh hf
      ((11493211 / 20000000 - (48211 / 80000) * F.r) - ν) hz hz' hcap_sel
    apply promote _ _ _ hconstI hb
    have hl := selected_inverse_marked_loss_line (11493211 / 20000000) (48211 / 80000) F.r
      (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hEnv := fun (hr1 : F.r < 1) =>
    envelope_chain_bounds_stage3 hconst hU.le hδ.le hδcap hx hx' hν.le hr1 hI0 hI hI_s1 hI_s2 hI_s3
  have hP_line : ∀ {g0 g1 : ℝ}, 1 / 2 ≤ g0 → g0 ≤ 3 / 5 → 1 / 2 ≤ g1 → g1 ≤ 13 / 20 →
      4 * g1 / 3 + 4 / 27 ≤ 2 * g0 →
      F.r ≤ Budget.crossing_line g0 g1 (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) →
      F.m < 1 / 2 → ν < (1 - 2 * F.m) / (9 / 2 + 12 * Δ) →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (1 - 2 * (2 * a - 1) * F.m -
          2 * ((2 * a - 1) * (q / (2 * a - 1))) * (1 - 2 * F.m) / (9 / 2 + 12 * Δ) +
          commonLoss ε εm F.mesh ν) := by
    intro g0 g1 hg0 hg0' hg1 hg1' hgap hr hm hv
    obtain ⟨hz, hz', hcap_pln⟩ := plain_requested_capacity_line g0 g1 Δ (q / (2 * a - 1))
      (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) F.r F.m ε ν
      hg0 hg0' hg1 hg1' hgap hΔ hx hx' ht_bounds.1 ht_bounds.2 hr hgeom.1 hεsmall hν.le hv
    have hb := F.plain_marked_count moments.base hU ha' hΔ hC hh hf
      ((1 - 2 * F.m) / (9 / 2 + 12 * Δ) - ν) hz hz' hcap_pln
    apply promote _ _ _ hconstP hb
    have hl := plain_marked_loss F.m (2 * a - 1) (q / (2 * a - 1)) Δ ε εm F.mesh ν
      hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    simpa only [hqx] using hl
  by_cases hB3 : Budget.inBoxB3' (2 * a - 1) (q / (2 * a - 1))
  · simp only [Budget.rowCountStage3, if_pos hB3, ← loss_add_eq_stage3]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage3_eq_inBoxB3' (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3
    have hcr := ht_eq ▸ Budget.crossing_B3_prime_mem_box hB3
    unfold Budget.crossing_B3' at hcr
    exact count_bound_of_line_branches_stage3 (11493211 / 20000000) (48211 / 80000)
      (F.rows.card : ℝ) (fiberConstant C height K₀) U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hconst hU.le hδ.le (by linarith only [hB3.2.1]) hx hx' ht_eq hΔ hΔ' hν.le hε
      hgeom.1 hgeom.2.1 hI0 hP0
      (fun hr1 hrc => promote _ _ _ le_rfl ((hEnv hr1).2.2 (by linarith only [hcr.1, hrc])) (by
        have hm := inverseExponent_line_anti (g0 := 11493211 / 20000000) (g1 := 48211 / 80000)
          (r₂ := min F.r (719 / 1000)) hδ.le (by norm_num) hx hx'
          (le_min hrc (by linarith only [hcr.2]))
        unfold shortExponent_line; linarith only [hm]))
      (hP_line (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  by_cases hB2 : Budget.inBoxB2' (2 * a - 1) (q / (2 * a - 1))
  · simp only [Budget.rowCountStage3, if_neg hB3, if_pos hB2, ← loss_add_eq_stage3]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage3_eq_inBoxB2' (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3 hB2
    have hcr := ht_eq ▸ Budget.crossing_B2_prime_mem_box hB2
    unfold Budget.crossing_B2' at hcr
    exact count_bound_of_line_branches_stage3 (2252051 / 4000000) (9383 / 16000)
      (F.rows.card : ℝ) (fiberConstant C height K₀) U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hconst hU.le hδ.le (by linarith only [hB2.2.1]) hx hx' ht_eq hΔ hΔ' hν.le hε
      hgeom.1 hgeom.2.1 hI0 hP0
      (fun hr1 hrc => promote _ _ _ le_rfl ((hEnv hr1).2.1 (by linarith only [hcr.1, hrc])) (by
        have hm := inverseExponent_line_anti (g0 := 2252051 / 4000000) (g1 := 9383 / 16000)
          (r₂ := min F.r (181 / 250)) hδ.le (by norm_num) hx hx'
          (le_min hrc (by linarith only [hcr.2]))
        unfold shortExponent_line; linarith only [hm]))
      (hP_line (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  by_cases hB1 : Budget.inBoxB1' (2 * a - 1) (q / (2 * a - 1))
  · simp only [Budget.rowCountStage3, if_neg hB3, if_neg hB2, if_pos hB1, ← loss_add_eq_stage3]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage3_eq_inBoxB1' (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3 hB2 hB1
    have hcr := ht_eq ▸ Budget.crossing_B1_prime_mem_box hB1
    unfold Budget.crossing_B1' at hcr
    have hd_hi := (Budget.inBoxB1'_bounds hB1).2.1
    exact count_bound_of_line_branches_stage3 (8498 / 15625) (14 / 25)
      (F.rows.card : ℝ) (fiberConstant C height K₀) U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hconst hU.le hδ.le (by linarith only [hd_hi]) hx hx' ht_eq hΔ hΔ' hν.le hε
      hgeom.1 hgeom.2.1 hI0 hP0
      (fun hr1 hrc => promote _ _ _ le_rfl ((hEnv hr1).1 (by linarith only [hcr.1, hrc])) (by
        have hm := inverseExponent_line_anti (g0 := 8498 / 15625) (g1 := 14 / 25)
          (r₂ := min F.r (457 / 625)) hδ.le (by norm_num) hx hx'
          (le_min hrc (by linarith only [hcr.2]))
        unfold shortExponent_line; linarith only [hm]))
      (hP_line (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · simp only [Budget.rowCountStage3, if_neg hB3, if_neg hB2, if_neg hB1]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage3_eq_outBoxB1' (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3 hB2 hB1
    have ht_bal := HeckeDetectorAdaptiveCutoff.cutoff_eq_balanced (2 * a - 1) q
      hδ hδcap hq0 hqδ
    have hP : F.r ≤ crossing (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) →
        F.m < 1 / 2 → ν < (1 - 2 * F.m) / (9 / 2 + 12 * Δ) →
        (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
          U ^ (1 - 2 * (2 * a - 1) * F.m -
            2 * ((2 * a - 1) * (q / (2 * a - 1))) * (1 - 2 * F.m) / (9 / 2 + 12 * Δ) +
            commonLoss ε εm F.mesh ν) := by
      intro hr hm hv
      obtain ⟨hz, hz', hcap⟩ := plain_requested_capacity Δ (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) F.r F.m ε ν
        hΔ hx hx' ht_bounds.1 ht_bounds.2 hr hgeom.1 (by linarith only [hεsmall]) hν.le hv
      have hb := F.plain_marked_count moments.base hU ha' hΔ hC hh hf
        ((1 - 2 * F.m) / (9 / 2 + 12 * Δ) - ν) hz hz' hcap
      apply promote _ _ _ hconstP hb
      have hl := plain_marked_loss F.m (2 * a - 1) (q / (2 * a - 1)) Δ ε εm F.mesh ν
        hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
      simpa only [hqx] using hl
    have hc' := count_bound_of_source_branches (F.rows.card : ℝ) (fiberConstant C height K₀)
      U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε hconst hU.le hδ.le hδcap hx hx' hΔ hΔ'
      ht_bounds.1 ht_bounds.2 hν.le hε hgeom.1 hgeom.2.1 hI0 hP0 hI hP
    have hid_out : max (shortExponent (2 * a - 1) (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q))
        (longExponent (2 * a - 1)
          (HeckeDetectorAdaptiveCutoff.cutoffStage3 (2 * a - 1) q)) =
        Budget.rowCount (2 * a - 1) (q / (2 * a - 1)) := by
      rw [ht_eq, ht_bal, balanced_count_identity hδ.le hδcap hx hx']
      exact balancedRowCount_eq_rowCount_stage3 hδ.le hδcap hx'
    refine promote _ _ _ le_rfl hc' ?_
    rw [hid_out]; unfold commonLoss; ring_nf; rfl

end HeckeDetectorCountFromMoments

namespace ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBatch
open HeckeDetectorWitnessRows HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst
open HeckeDetectorRowCount HeckeDetectorAdaptiveCutoff HeckeDetectorFiberPartition
open ProbePhysical ProbeMellinBoundary ProbeRaySlots

local notation "O" => Eisenstein.O

/-- Adaptive row-count exponent with `Budget.rowCountStage3` on balanced bins `δ ≤ 5/6`. -/
def adaptiveRowExponentStage3 (δ q Δ ε εm slotMesh ν : ℝ) : ℝ :=
  if δ ≤ 5 / 6 then Budget.rowCountStage3 δ (q / δ) + Δ / 4 + 159 * ε + εm + slotMesh + 7 * ν
  else 1 - δ + 78 * ε + εm

theorem balanced_adaptive_count_from_raw_moments_stage3
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    ∃ c κ K₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < κ ∧ 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ ν C height q : ℝ) (i : ℕ),
      1 < U → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → 0 ≤ ε → ε ≤ 1 / 1000 →
      0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type*} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage3 (2 * a - 1) q) T allowance i),
      B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots U ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external U) u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage3 (B.fiber bin j J K hne) Δ c κ C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (Budget.rowCountStage3 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν) := by
  obtain ⟨c, κ, K₀, hc, hc1, hκ, hK, hcount⟩ :=
    HeckeDetectorCountFromMoments.count_from_raw_moments_stage3
      M H hH S φ hφ hφc hφp hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  refine ⟨c, κ, K₀, hc, hc1, hκ, hK, ?_⟩
  filter_upwards [hcount] with U hcount
  intro a ε T allowance Δ ν C height q i hU ha hd hε hε' hΔ hΔ' hν hC hh hf Label Slot _ B
    hne hq hmom
  have hqb := HeckeDetectorFixedAmplitudeCount.batch_mean_bounds B hne (by linarith) q hq
  have hb := B.card_bound (fiberConstant C height K₀)
    (fun _ => Budget.rowCountStage3 (2 * a - 1) (q / (2 * a - 1)) +
      Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν)
    (fiberConstant_bounds C height K₀ hC hh hK).1 (zero_lt_one.trans hU) (by
      intro bin j J K hnef
      exact hcount a ε T allowance Δ ν C height q i hU ha hd hε hε' hΔ hΔ' hν hC hh hf
        hqb.1 hqb.2 (B.fiber bin j J K hnef)
        (HeckeDetectorFixedAmplitudeCount.fiber_mean_eq B q hq bin j J K hnef)
        (hmom bin j J K hnef))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hb

theorem high_adaptive_count_from_raw_moments_stage3
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    ∃ c κ K₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < κ ∧ 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ C height q : ℝ) (i : ℕ),
      1 < U → 5 / 6 < 2 * a - 1 → a ≤ 1 → 0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type*} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage3 (2 * a - 1) q) T allowance i),
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage3 (B.fiber bin j J K hne) Δ c κ C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (1 - (2 * a - 1) + 78 * ε + εm) := by
  obtain ⟨c, κ, K₀, hc, hc1, hκ, hK, hcount⟩ :=
    HeckeDetectorHighBatchCount.high_batch_count_from_raw_moments
      M H hH S φ hφ hφc hφp hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  refine ⟨c, κ, K₀, hc, hc1, hκ, hK, ?_⟩
  filter_upwards [hcount] with U hcount
  intro a ε T allowance Δ C height q i hU ha ha' hε hε' hC hh hf
  rw [cutoffStage3_eq_high (2 * a - 1) q ha]
  intro Label Slot _ B hmom
  exact hcount a ε T allowance Δ C height i hU ha.le ha' hε hε' hC hh hf B
    (fun bin j J K hne => (hmom bin j J K hne).base)

section WithModulus
variable (M : Ideal O) [NeZero M]
local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)

/-- Moment bounds for every retained source batch under `cutoffStage3` and `MomentsStage3`. -/
def SourceMomentsAtStage3 {N : ℕ} (S : Finset (Ideal O)) (hS : ∀ P ∈ S, Prime P)
    (η : Character) (rows : Finset FreeRow) (ell : Fin N → ℝ) (W : Fin N → ℝ → ℂ)
    (Z d a ε τ dmax b slotMesh binWidth : ℝ) (i : ℕ) (z : ℂ)
    (Δ c κ C height εm : ℝ) : Prop :=
  ∀ q : ℝ, ∀ B : Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin N)
      (Z ^ d) a ε (cutoffStage3 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i,
    B.rows ⊆ rows → B.data = sourceMomentData M H hH S hS η →
    B.reverse = sourceMomentReverse M H → B.slots = Finset.univ →
    B.widths = (fun j => ell j / d) → B.profile = W → B.upper = (fun _ => b) →
    B.external = (fun _ => z) → B.mesh = slotMesh → B.binWidth = binWidth →
    (∀ u ∈ B.rows, ∀ j, B.family u j = sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j) →
    ∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
      MomentsStage3 (B.fiber bin j J K hne) Δ c κ C height εm

theorem actual_source_amplitude_batches_stage3 (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hmax : ∀ P ∈ S, P.IsMaximal) (η : Character)
    (dmin dmax τ ε e κ heightCost margin mesh binWidth : ℝ) (I : ℕ)
    (hdmin : 0 < dmin) (hdmax : dmin ≤ dmax) (hdtop : dmax ≤ 37 / 42) (hτ : 0 < τ)
    (hτzero : τ < dmin / 2) (hτheight : 4 * τ < dmin * heightCost)
    (hε : 0 < ε) (he : 0 < e) (he' : e < 1 / 1000) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hheightCost : 0 ≤ heightCost) (hmargin : 0 < margin) (hm : 0 ≤ mesh) (hb : 0 < binWidth)
    (hbudget : 12 * e * ((22 : ℝ) + 2) + 8 * κ + 2 * heightCost ≤ ε / 2) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
    ∀ (U : ℝ) (rows : Finset FreeRow), rows.Nonempty → rows ⊆ rowBand (Z ^ (1 / 100 : ℝ)) U →
      (∀ u ∈ rows, (calibrationForSet S hmax).residueMonoid u.val ≠ 0) →
      (∀ u ∈ rows, rowNorm u ≤ Z ^ (d - margin)) →
    ∀ (a : ℝ) (i : ℕ), i ≤ I → 51 / 100 < a → a ≤ 1 →
      (∀ u ∈ rows, detectorMaximum
        (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3 * (i + 1 : ℕ) * Z ^ τ) < a + 2 * e) →
      (∀ u ∈ rows, a ≤ detectorMaximum
        (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        ((3 * i : ℕ) * Z ^ τ)) →
    ∀ (N : ℕ) (ell : Fin N → ℝ), (∀ j, 0 < ell j) → (∀ j, ell j ≤ dmin * mesh) →
      (∑ j, ell j) = 1 / 6 →
    ∀ (W : Fin N → ℝ → ℂ) (upper : Fin N → ℝ) (z : Fin N → ℂ),
    let Q := physical M H (fun u : FreeRow => u.val) W upper (fun j => ell j / d) z (Z ^ d)
    ∀ bin : BinLabel (Finset.univ : Finset (Fin N)) ((2 * a - 1) / 2) binWidth,
    let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) binWidth hb
      (fun j => ell j / d) Q bin
    rows'.Nonempty →
    let q := classMean Finset.univ ((2 * a - 1) / 2) binWidth (fun j => ell j / d) bin
    ∃ B : Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin N)
        (Z ^ d) a ε (cutoffStage3 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i,
      B.rows = rows' ∧ B.data = sourceMomentData M H hH S hS.prime η ∧
      B.reverse = sourceMomentReverse M H ∧ B.slots = Finset.univ ∧
      B.widths = (fun j => ell j / d) ∧ B.profile = W ∧ B.upper = upper ∧ B.external = z ∧
      B.mesh = mesh ∧ B.binWidth = binWidth ∧
      (∀ u ∈ rows', ∀ j, B.family u j =
        sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j) ∧
      (∀ u ∈ B.rows, rowMean B.slots (Z ^ d) ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val)
          B.profile B.upper B.widths B.external (Z ^ d)) u = q) := by
  have hbatches := actual_source_batch M H hH S hS hmax η
    dmin dmax τ ε e κ heightCost margin mesh binWidth I hdmin hdmax hdtop hτ hτzero hτheight
    hε he he' hκ hκ' hheightCost hmargin hm hb hbudget
  filter_upwards [hbatches] with Z hbatch
  intro d hd hd' U rows _hne hrows hcal hrow a i hi ha ha' hnext hcurrent N ell hell hsmall hsum
    W upper z
  dsimp only
  intro bin hne'
  let Q := physical M H (fun u : FreeRow => u.val) W upper (fun j => ell j / d) z (Z ^ d)
  let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) binWidth hb
    (fun j => ell j / d) Q bin
  let q := classMean Finset.univ ((2 * a - 1) / 2) binWidth (fun j => ell j / d) bin
  have hsub : rows' ⊆ rows := Finset.filter_subset _ _
  have hcut := cutoffStage3_bounds (2 * a - 1) q (by linarith)
  obtain ⟨B, hBr, hBd, hRev, hSlots, hWidths, hW, hUpper, hZ, hMesh, hBin, hFam⟩ :=
    hbatch d hd hd' U rows' hne' (hsub.trans hrows)
      (fun u hu => hcal u (hsub hu)) (fun u hu => hrow u (hsub hu)) a i hi ha ha'
      (fun u hu => hnext u (hsub hu)) (fun u hu => hcurrent u (hsub hu))
      (cutoffStage3 (2 * a - 1) q) hcut.1 hcut.2 N ell hell hsmall hsum W upper z
  refine ⟨B, hBr, hBd, hRev, hSlots, hWidths, hW, hUpper, hZ, hMesh, hBin, hFam, ?_⟩
  intro u hu
  have hu' : u ∈ rows' := hBr ▸ hu
  rw [hSlots, hWidths, hW, hUpper, hZ, hBin]
  exact rowMean_eq rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) binWidth hb
    (fun j => ell j / d) Q bin u hu'

end WithModulus
end ProbeHighRowFamily

namespace ProbeFinalAssembly
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBatch
open HeckeDetectorWitnessRows HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst
open HeckeDetectorRowCount HeckeDetectorAdaptiveCutoff HeckeDetectorFiberPartition
open ProbeHighRowFamily ProbePhysical ProbeMellinBoundary ProbeRaySlots Parameters

local notation "O" => Eisenstein.O

structure CountParametersStage3 (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ) (εm : ℝ) where
  cB : ℝ
  kB : ℝ
  cH : ℝ
  kH : ℝ
  cB_pos : 0 < cB
  cB_one : cB ≤ 1
  kB_pos : 0 < kB
  cH_pos : 0 < cH
  cH_one : cH ≤ 1
  kH_pos : 0 < kH
  balanced : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ ν C height q : ℝ) (i : ℕ),
      1 < U → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → 0 ≤ ε → ε ≤ 1 / 1000 →
      0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage3 (2 * a - 1) q) T allowance i),
      B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots U ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external U) u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage3 (B.fiber bin j J K hne) Δ cB kB C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (Budget.rowCountStage3 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν)
  high : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ C height q : ℝ) (i : ℕ),
      1 < U → 5 / 6 < 2 * a - 1 → a ≤ 1 → 0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage3 (2 * a - 1) q) T allowance i),
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage3 (B.fiber bin j J K hne) Δ cH kH C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (1 - (2 * a - 1) + 78 * ε + εm)

theorem exists_count_parameters_stage3
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    Nonempty (CountParametersStage3 M H εm) := by
  obtain ⟨cB, kB, KB, hcB, hcB1, hkB, hKB, hbalanced⟩ :=
    balanced_adaptive_count_from_raw_moments_stage3 M H hH S φ hφ hφc hφp hφ0 hφne
      a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  obtain ⟨cH, kH, KH, hcH, hcH1, hkH, hKH, hhigh⟩ :=
    high_adaptive_count_from_raw_moments_stage3 M H hH S φ hφ hφc hφp hφ0 hφne
      a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  exact ⟨⟨cB, kB, cH, kH, hcB, hcB1, hkB, hcH, hcH1, hkH, ⟨KB, hKB, hbalanced⟩, ⟨KH, hKH, hhigh⟩⟩⟩

theorem source_count_parameters_stage3 {Δ : ℝ} {D : HighData Δ} (F : SourceData D)
    {εm : ℝ} (hεm : 0 < εm) :
    Nonempty (CountParametersStage3 F.modulus ⊤ εm) :=
  exists_count_parameters_stage3 F.modulus ⊤ le_top F.S F.w F.smooth F.compact
    F.positive_support (fun x => (F.bounded x).1) F.nonzero 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) F.support (fun x => (F.bounded x).2) εm hεm

theorem balanced_source_count_from_raw_moments_stage3
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (Label : Type) [Fintype Label] (N n : ℕ)
    (dmin dmax τ logCost heightCost momentCost binWidth εm : ℝ)
    (hdmin : 0 < dmin) (hdmax : 0 < dmax) (hτ : 0 < τ)
    (hl : 0 < logCost) (hh : τ < heightCost) (hb : 0 < binWidth)
    (counts : CountParametersStage3 M H εm) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
      ∀ (a ε Δ ν C q : ℝ) (i : ℕ), i ≤ n → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → a ≤ 1 →
        0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C →
      ∀ {Slot : Type} (B : Batch M H Label Slot (Z ^ d) a ε
        (cutoffStage3 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i),
      B.slots.card ≤ N → B.binWidth = binWidth → B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots (Z ^ d) ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external (Z ^ d))
          u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage3 (B.fiber bin j J K hne) Δ counts.cB counts.kB
          (C * Z ^ momentCost) (Z ^ heightCost) εm) →
      (B.rows.card : ℝ) ≤ K * C * Z ^ (logCost + heightCost + momentCost) *
        (Z ^ d) ^ (Budget.rowCountStage3 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν) := by
  obtain ⟨K₀, hK₀, hcount⟩ := counts.balanced
  obtain ⟨K, hK, hpref⟩ := source_count_prefactor_eventually (Label := Label)
    N dmin dmax logCost heightCost momentCost binWidth K₀ hdmin hdmax hl (by linarith) hb
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_all_rpow_ge hcount dmin hdmin, hpref,
    source_count_frequency_eventually n dmax τ heightCost hdmax hτ hh,
    eventually_all_rpow_ge (eventually_gt_atTop (1 : ℝ)) dmin hdmin,
    eventually_ge_atTop (1 : ℝ)] with Z hcount hpref hfreq hU hZ
  intro d hd hd' a ε Δ ν C q i hi ha haδ ha' hε hε' hΔ hΔ' hν hC Slot B hslots hbin hne hq hmom
  have hcard := hcount d hd a ε (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) Δ ν
    (C * Z ^ momentCost) (Z ^ heightCost) q i (hU d hd) ha haδ hε hε' hΔ hΔ' hν (by positivity)
    (by positivity) (hfreq d hd' i hi) B hne hq hmom
  apply hcard.trans
  exact mul_le_mul_of_nonneg_right
    (hpref d hd hd' C a ε (cutoffStage3 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i
      hC ha' B hslots hbin) (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)

theorem high_source_count_from_raw_moments_stage3
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (Label : Type) [Fintype Label] (N n : ℕ)
    (dmin dmax τ logCost heightCost momentCost binWidth εm : ℝ)
    (hdmin : 0 < dmin) (hdmax : 0 < dmax) (hτ : 0 < τ)
    (hl : 0 < logCost) (hh : τ < heightCost) (hb : 0 < binWidth)
    (counts : CountParametersStage3 M H εm) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
      ∀ (a ε Δ C q : ℝ) (i : ℕ), i ≤ n → 5 / 6 < 2 * a - 1 → a ≤ 1 →
        0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ C →
      ∀ {Slot : Type} (B : Batch M H Label Slot (Z ^ d) a ε
        (cutoffStage3 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i),
      B.slots.card ≤ N → B.binWidth = binWidth →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage3 (B.fiber bin j J K hne) Δ counts.cH counts.kH
          (C * Z ^ momentCost) (Z ^ heightCost) εm) →
      (B.rows.card : ℝ) ≤ K * C * Z ^ (logCost + heightCost + momentCost) *
        (Z ^ d) ^ (1 - (2 * a - 1) + 78 * ε + εm) := by
  obtain ⟨K₀, hK₀, hcount⟩ := counts.high
  obtain ⟨K, hK, hpref⟩ := source_count_prefactor_eventually (Label := Label)
    N dmin dmax logCost heightCost momentCost binWidth K₀ hdmin hdmax hl (by linarith) hb
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_all_rpow_ge hcount dmin hdmin, hpref,
    source_count_frequency_eventually n dmax τ heightCost hdmax hτ hh,
    eventually_all_rpow_ge (eventually_gt_atTop (1 : ℝ)) dmin hdmin,
    eventually_ge_atTop (1 : ℝ)] with Z hcount hpref hfreq hU hZ
  intro d hd hd' a ε Δ C q i hi ha ha' hε hε' hC Slot B hslots hbin hmom
  have hcard := hcount d hd a ε (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) Δ
    (C * Z ^ momentCost) (Z ^ heightCost) q i (hU d hd) ha ha' hε hε' (by positivity)
    (by positivity) (hfreq d hd' i hi) B hmom
  apply hcard.trans
  exact mul_le_mul_of_nonneg_right
    (hpref d hd hd' C a ε (cutoffStage3 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i
      hC ha' B hslots hbin) (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)

theorem adaptive_source_count_from_raw_moments_stage3
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (Label : Type) [Fintype Label] (N n : ℕ)
    (dmin dmax τ logCost heightCost momentCost binWidth εm : ℝ)
    (hdmin : 0 < dmin) (hdmax : 0 < dmax) (hτ : 0 < τ)
    (hl : 0 < logCost) (hh : τ < heightCost) (hb : 0 < binWidth)
    (counts : CountParametersStage3 M H εm) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
      ∀ (a ε Δ ν C q : ℝ) (i : ℕ), i ≤ n → 51 / 100 < a → a ≤ 1 →
        0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C →
      ∀ {Slot : Type} (B : Batch M H Label Slot (Z ^ d) a ε
        (cutoffStage3 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i),
      B.slots.card ≤ N → B.binWidth = binWidth → B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots (Z ^ d) ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external (Z ^ d))
          u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage3 (B.fiber bin j J K hne) Δ
          (if 2 * a - 1 ≤ 5 / 6 then counts.cB else counts.cH)
          (if 2 * a - 1 ≤ 5 / 6 then counts.kB else counts.kH)
          (C * Z ^ momentCost) (Z ^ heightCost) εm) →
      (B.rows.card : ℝ) ≤ K * C * Z ^ (logCost + heightCost + momentCost) *
        (Z ^ d) ^ (adaptiveRowExponentStage3 (2 * a - 1) q Δ ε εm B.mesh ν) := by
  obtain ⟨KB, hKB, hbalanced⟩ := balanced_source_count_from_raw_moments_stage3
    M H Label N n dmin dmax τ logCost heightCost momentCost binWidth εm hdmin hdmax hτ hl hh hb
    counts
  obtain ⟨KH, hKH, hhigh⟩ := high_source_count_from_raw_moments_stage3
    M H Label N n dmin dmax τ logCost heightCost momentCost binWidth εm hdmin hdmax hτ hl hh hb
    counts
  refine ⟨max KB KH, lt_of_lt_of_le hKB (le_max_left _ _), ?_⟩
  filter_upwards [hbalanced, hhigh, eventually_ge_atTop (1 : ℝ)] with Z hb' hh' _hZ
  intro d hd hd' a ε Δ ν C q i hi ha ha' hε hε' hΔ hΔ' hν hC Slot B hslots hbin hne hq hmom
  by_cases hδ : 2 * a - 1 ≤ 5 / 6
  · simp only [if_pos hδ] at hmom
    have hc := hb' d hd hd' a ε Δ ν C q i hi ha hδ ha' hε hε' hΔ hΔ' hν hC B hslots hbin hne hq hmom
    simp only [adaptiveRowExponentStage3, if_pos hδ]
    exact hc.trans (by gcongr; exact le_max_left _ _)
  · simp only [if_neg hδ] at hmom
    have hc := hh' d hd hd' a ε Δ C q i hi (lt_of_not_ge hδ) ha' hε hε' hC B hslots hbin hmom
    simp only [adaptiveRowExponentStage3, if_neg hδ]
    exact hc.trans (by gcongr; exact le_max_right _ _)

section NonfloorClass
variable (M : Ideal O) [NeZero M]
local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)

/-- Fixed Stage-3 lever-arm count parameters give the upgraded nonfloor amplitude-class estimate. -/
theorem actual_nonfloor_class_from_raw_moments_stage3
    (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh margin loss : ℝ)
    (he : 0 < e) (he1 : e < 1 / 1000) (heps : 0 < eps) (hc : 0 < c) (hcb : c ≤ b) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hdmin : 0 < dmin) (hdmax : 0 ≤ dmax) (hdRange : dmin ≤ dmax) (hrmin : 0 < rmin)
    (hτ : 0 < τ) (hε : 0 < ε) (hκ : 0 < κ) (hcost : 0 ≤ cost) (hmesh : 0 < mesh)
    (hbudget : 8 * e * R + κ ≤ ε) (hgap : ε < rmin * mesh) (hmargin : 0 < margin)
    (hheight : 2 * τ < dmin * cost) (hloss : τ * (2 + 4 * eps) < loss)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (4 * e) S)
    (hmax : ∀ P ∈ S, P.IsMaximal)
    (ell : Fin N → ℝ) (hell : Function.Injective ell)
    (hello : ∀ j, dmax * rmin ≤ ell j) (hellhi : ∀ j, ell j ≤ dmin * R)
    (W : Fin N → ℝ → ℂ)
    (hWs : ∀ j, Function.support (W j) ⊆ Ioo c b) (hW : ∀ j, ContDiff ℝ ∞ (W j))
    (hWB : ∀ j t, ‖W j t‖ ≤ A) (hellsum : ∑ j, ell j = 1 / 6)
    (hdtop : dmax ≤ 37 / 42) (hε1 : ε ≤ 1 / 1000) (hκ1 : κ ≤ 1)
    (hτzero : τ < dmin / 2) (hτheight : 4 * τ < dmin * cost)
    (hwbudget : 12 * e * ((22 : ℝ) + 2) + 8 * κ + 2 * cost ≤ ε / 2)
    (εm Δ ν logCost heightCost momentCost : ℝ)
    (_hεm : 0 < εm) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) (hν : 0 < ν)
    (hlog : 0 < logCost) (hMomentHeight : τ < heightCost)
    (counts : CountParametersStage3 M H εm) :
    ∃ C : ℝ, 0 < C ∧
    ∀ η : Character, ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax → ∀ (v a C0 : ℝ), 0 ≤ v → 51 / 100 < a → a ≤ 1 → 0 ≤ C0 →
      ∀ rows : Finset FreeRow,
      (∀ u ∈ rows, u.val ≠ 1 ∧ Z ^ (1 / 100 : ℝ) ≤ rowNorm u ∧
        (calibrationForSet S hmax).residueMonoid u.val ≠ 0 ∧ rowNorm u ≤ Z ^ (d - margin)) →
      (∀ u ∈ rows, Z ^ v ≤ rowNorm u ∧ rowNorm u ≤ 2 * Z ^ v) →
      ∀ i : ℕ, i ≤ n →
      (∀ u ∈ rows, detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3 * (i + 1 : ℕ) * Z ^ τ) < a + 2 * e) →
      (∀ u ∈ rows, a ≤ detectorMaximum
        (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        ((3 * i : ℕ) * Z ^ τ)) →
      let Y : Fin N → ℝ := fun j => Z ^ (ell j)
      let T : Fin N → Finset ProbePhysical.PrimeIdeal :=
        fun j => pool (RayQuotient.identityClass M H) S c b (Y j)
      ∀ t : HeightSpace,
        ((|t.1.1| ≤ (3 * i + 1 : ℕ) * Z ^ τ ∧ |t.2| ≤ (3 * i + 1 : ℕ) * Z ^ τ) ∧
          |t.1.2| ≤ (3 * i + 1 : ℕ) * Z ^ τ) →
      let z : ℂ := (17 / 50 : ℂ) + t.1.2 * Complex.I
      SourceMomentsAtStage3 M H hH S hS.prime η rows ell W Z d a ε τ dmax b R mesh i z Δ
        (if 2 * a - 1 ≤ 5 / 6 then counts.cB else counts.cH)
        (if 2 * a - 1 ≤ 5 / 6 then counts.kB else counts.kH)
        (C0 * Z ^ momentCost) (Z ^ heightCost) εm →
      let Q := physical M H (fun u : FreeRow => u.val) W (fun _ => b)
        (fun j => ell j / d) (fun _ => z) (Z ^ d)
      ∀ bin : BinLabel (Finset.univ : Finset (Fin N)) ((2 * a - 1) / 2) mesh,
      let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) mesh hmesh
        (fun j => ell j / d) Q bin
      let q := classMean Finset.univ ((2 * a - 1) / 2) mesh (fun j => ell j / d) bin
      rows'.Nonempty → 0 ≤ q ∧ q ≤ (2 * a - 1) / 2 ∧
      ‖cubeArithmeticSum S hS hmax η rows' T (nonfloorPoolOutside M H S N c b Y) W Y a e t‖ ≤
        C * C0 * (η.modulus.absNorm : ℝ) ^ (2 * eps) *
          Z ^ (logCost + heightCost + momentCost +
            d * adaptiveRowExponentStage3 (2 * a - 1) q Δ ε εm R ν +
            v * (a - 1 / 2 + 12 * e + eps * (N + 8) - 17 / 50) + loss - 2 / 75 + q / 6 + mesh / 6) := by
  have hdmax0 : 0 < dmax := hdmin.trans_le hdRange
  obtain ⟨K, hK, hcount⟩ :=
    adaptive_source_count_from_raw_moments_stage3 M H
      (Sum Bool (RayQuotient.Characters M H)) N n dmin dmax τ logCost heightCost momentCost mesh εm
      hdmin hdmax0 hτ hlog hMomentHeight hmesh counts
  obtain ⟨C, hC, hphysical⟩ :=
    actual_class_cube_arithmetic M H hH N n e eps c b A R dmin dmax rmin τ ε κ cost mesh
      (1 / 100) margin loss he he1 heps hc hcb hA hR hdmin hdmax hdRange hrmin hτ hε hκ hcost
      hmesh (by norm_num) hbudget hgap hmargin hheight hloss S hS hfirst hmax ell hell hello
      hellhi W hWs hW hWB hellsum
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro η
  have hbatches := actual_source_amplitude_batches_stage3 M H hH S hS hmax η
    dmin dmax τ ε e κ cost margin R mesh n hdmin hdRange hdtop hτ hτzero hτheight
    hε he he1 hκ hκ1 hcost hmargin hR hmesh hwbudget
  filter_upwards [hphysical η, hcount, hbatches, eventually_gt_atTop (1 : ℝ)] with Z hphysical
    hcount hbatch hZ
  intro d hd hd' v a C0 hv ha ha' hC0 rows hrows hnorm i hi hnext hcurrent
  dsimp only
  intro t ht hmom bin hne
  have hZp : 0 < Z := zero_lt_one.trans hZ
  have hd0 : 0 < d := hdmin.trans_le hd
  let z : ℂ := (17 / 50 : ℂ) + t.1.2 * Complex.I
  let Q := physical M H (fun u : FreeRow => u.val) W (fun _ => b)
    (fun j => ell j / d) (fun _ => z) (Z ^ d)
  let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) mesh hmesh
    (fun j => ell j / d) Q bin
  let q := classMean Finset.univ ((2 * a - 1) / 2) mesh (fun j => ell j / d) bin
  have hsub : rows' ⊆ rows := Finset.filter_subset _ _
  have hrowne : rows.Nonempty := hne.mono hsub
  have hband : rows ⊆ rowBand (Z ^ (1 / 100 : ℝ)) (2 * Z ^ v + 1) := by
    intro u hu
    exact mem_rowBand.mpr ⟨(hrows u hu).1, (hrows u hu).2.1, by linarith [(hnorm u hu).2]⟩
  have hellpos (j : Fin N) : 0 < ell j := (mul_pos hdmax0 hrmin).trans_le (hello j)
  obtain ⟨B, hBr, hBd, hRev, hSlots, hWidths, hW', hUpper, hExternal, hMesh, hBin, hFam, hMean⟩ :=
    hbatch d hd hd' (2 * Z ^ v + 1) rows hrowne hband (fun u hu => (hrows u hu).2.2.1)
      (fun u hu => (hrows u hu).2.2.2) a i hi ha ha' hnext hcurrent
      N ell hellpos hellhi hellsum W (fun _ => b) (fun _ => z) bin hne
  have hBsub : B.rows ⊆ rows := hBr ▸ hsub
  have hBfam : ∀ u ∈ B.rows, ∀ j,
      B.family u j = sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j :=
    fun u hu j => hFam u (hBr ▸ hu) j
  have hraw := hmom q B hBsub hBd hRev hSlots hWidths hW' hUpper hExternal hMesh hBin hBfam
  have hcard := hcount d hd hd' a ε Δ ν C0 q i hi ha ha' hε.le hε1 hΔ hΔ1 hν hC0 B
    (by rw [hSlots]; simp) hBin (hBr.symm ▸ hne) hMean hraw
  rw [hBr, hMesh] at hcard
  have hqb := classMean_bounds rows Finset.univ (Z ^ d) (2 * a - 1) mesh hmesh
    (fun j => ell j / d) Q bin (by linarith) (fun j _ => div_nonneg (hellpos j).le hd0.le)
    (by rw [source_slot_length_sum Finset.univ ell d hellsum]; positivity) hne
  refine ⟨hqb.1, hqb.2, ?_⟩
  have hp := hphysical d hd hd' v a q (K * C0 * Z ^ (logCost + heightCost + momentCost))
    (adaptiveRowExponentStage3 (2 * a - 1) q Δ ε εm R ν) hv ha.le ha' (by positivity) rows'
    (fun u hu => hrows u (hsub hu)) (fun u hu => hnorm u (hsub hu)) hcard i hi
    (fun u hu => hnext u (hsub hu)) t ht
    (fun u hu => source_amplitude_class_mean M H ell W Z d b a mesh z hZp hd0.ne' hmesh rows bin u hu)
  apply hp.trans_eq
  rw [show logCost + heightCost + momentCost +
      d * adaptiveRowExponentStage3 (2 * a - 1) q Δ ε εm R ν +
      v * (a - 1 / 2 + 12 * e + eps * (N + 8) - 17 / 50) + loss - 2 / 75 + q / 6 + mesh / 6 =
      (logCost + heightCost + momentCost) + (d * adaptiveRowExponentStage3 (2 * a - 1) q Δ ε εm R ν +
      v * (a - 1 / 2 + 12 * e + eps * (N + 8) - 17 / 50) + loss - 2 / 75 + q / 6 + mesh / 6) by ring,
    Real.rpow_add hZp (logCost + heightCost + momentCost)]
  ring

end NonfloorClass
end ProbeFinalAssembly

/-! ### Three-Stage Lever-Arm Envelope Chaining and Combined Source Moments -/

namespace Stage3LeverArmDualRowMoments

open HeckeFamily HeckeDyadic HeckeInverseAmplification
open HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorCoefficientTransfer
open HeckeDetectorAdaptiveCutoff ProbePhysical ProbeHighRowFamily
open ProbeFinalAssembly ProbeFinalAssemblyCertifiedBands Parameters
open JointLogSeparation SubSevenEighthsHighTransport
open Stage2ParentPoissonEnergy Stage2CoreColumnEnergy Stage2DualRowMoments
open SubFarkasSelectedInverseMoments
open GaloisForLFunctions.FamilyContinuationTheory.Budget

local notation "O" => Eisenstein.O

theorem stageSpec3A_envNext_eq {r : ℝ} (hr : r ≤ 457 / 625) :
    stageSpec3A.envNext r = stageSpec3A.line r := by
  unfold StageStepSpec.envNext StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A
  exact max_eq_left (by linarith only [hr])

theorem stageSpec3A_envValid : EnvelopeValid stageSpec3A.envNext stageSpec3A.r_lo where
  r_lo_bounds := by unfold stageSpec3A; norm_num
  at_457 := by
    rw [stageSpec3A_envNext_eq le_rfl]
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A
    norm_num
  lip := by
    intro r₁ r₂ _ hr12 hr2
    rw [stageSpec3A_envNext_eq (hr12.trans hr2), stageSpec3A_envNext_eq hr2]
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A
    exact ⟨by linarith only [hr12], by linarith only [hr12]⟩
  excess := by
    intro r hr0 hr1
    rw [stageSpec3A_envNext_eq hr1]
    exact stageSpec3A_valid.excess_bound_on_interval hr0 (by unfold stageSpec3A; exact hr1)
  bounds := by
    intro r hr0 hr1
    rw [stageSpec3A_envNext_eq hr1]
    dsimp only [StageStepSpec.line, StageStepSpec.g0, StageStepSpec.g1, stageSpec3A] at hr0 ⊢
    exact ⟨by linarith only [hr1], by linarith only [hr0]⟩

theorem stageSpec3B_envNext_lo (r : ℝ) (_hr0 : stageSpec3B.r_lo ≤ r) (hr1 : r ≤ stageSpec3B.r_top) :
    stageSpec3B.envNext r = stageSpec3B.line r := by
  have hr457 : r ≤ 457 / 625 := by dsimp only [stageSpec3B] at hr1; linarith only [hr1]
  change max (stageSpec3B.line r) (stageSpec3A.envNext r) = stageSpec3B.line r
  rw [stageSpec3A_envNext_eq hr457]
  dsimp only [StageStepSpec.line, StageStepSpec.g0, StageStepSpec.g1, stageSpec3B, stageSpec3A] at hr1 ⊢
  exact max_eq_left (by linarith only [hr1])

theorem stageSpec3B_envNext_hi (r : ℝ) (hr0 : stageSpec3B.r_top ≤ r) (hr1 : r ≤ 457 / 625) :
    stageSpec3B.envNext r = stageSpec3B.envPrev r := by
  change max (stageSpec3B.line r) (stageSpec3A.envNext r) = stageSpec3A.envNext r
  rw [stageSpec3A_envNext_eq hr1]
  dsimp only [StageStepSpec.line, StageStepSpec.g0, StageStepSpec.g1, stageSpec3B, stageSpec3A] at hr0 ⊢
  exact max_eq_right (by linarith only [hr0])

theorem stageSpec3B_envValid : EnvelopeValid stageSpec3B.envNext stageSpec3B.r_lo :=
  envelopeValid_patch stageSpec3B_valid rfl stageSpec3A_envValid
    stageSpec3B_envNext_lo stageSpec3B_envNext_hi

theorem stageSpec3C_envNext_lo (r : ℝ) (hr0 : stageSpec3C.r_lo ≤ r) (hr1 : r ≤ stageSpec3C.r_top) :
    stageSpec3C.envNext r = stageSpec3C.line r := by
  have hr2_lo : stageSpec3B.r_lo ≤ r := by dsimp only [stageSpec3C, stageSpec3B] at hr0 ⊢; linarith only [hr0]
  have hr2_hi : r ≤ stageSpec3B.r_top := by dsimp only [stageSpec3C, stageSpec3B] at hr1 ⊢; linarith only [hr1]
  change max (stageSpec3C.line r) (stageSpec3B.envNext r) = stageSpec3C.line r
  rw [stageSpec3B_envNext_lo r hr2_lo hr2_hi]
  dsimp only [StageStepSpec.line, StageStepSpec.g0, StageStepSpec.g1, stageSpec3C, stageSpec3B] at hr1 ⊢
  exact max_eq_left (by linarith only [hr1])

theorem stageSpec3C_envNext_hi (r : ℝ) (hr0 : stageSpec3C.r_top ≤ r) (_hr1 : r ≤ 457 / 625) :
    stageSpec3C.envNext r = stageSpec3C.envPrev r := by
  change max (stageSpec3C.line r) (stageSpec3B.envNext r) = stageSpec3B.envNext r
  have hle_s2 : stageSpec3C.line r ≤ stageSpec3B.line r := by
    dsimp only [StageStepSpec.line, StageStepSpec.g0, StageStepSpec.g1, stageSpec3C, stageSpec3B] at hr0 ⊢
    linarith only [hr0]
  have hs2_le : stageSpec3B.line r ≤ stageSpec3B.envNext r := le_max_left _ _
  exact max_eq_right (hle_s2.trans hs2_le)

theorem stageSpec3C_envValid : EnvelopeValid stageSpec3C.envNext stageSpec3C.r_lo :=
  envelopeValid_patch stageSpec3C_valid rfl stageSpec3B_envValid
    stageSpec3C_envNext_lo stageSpec3C_envNext_hi

/-- Three-stage lever-arm complete-factor recursion producing `EnvDeletedSourceEnergy` at error
multiples `17`, `33`, and `49` across `stageSpec3A.envNext`, `stageSpec3B.envNext`, `stageSpec3C.envNext`. -/
theorem stage3ABC_deleted_source_energy
    (hβ51 : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta)
    (D D_dual : Parameters.HighData subDelta)
    (ht_eq : D_dual.t = D.t)
    (h2000_eps : 2000 * D_dual.ε ≤ D_dual.t)
    (h2000_e : 2000 * D_dual.e ≤ D_dual.t)
    (hfine_dual : ∀ k, D_dual.ell k ≤ detectorMesh subDelta D_dual.t / 200)
    (emb : Fin D.N ↪ Fin D_dual.N)
    (hemb : ∀ j, D_dual.ell (emb j) = (2 / 3 : ℝ) * D.ell j)
    (F_dual : ProbeFinalAssembly.SourceData D_dual) :
    EnvDeletedSourceEnergy D D_dual F_dual (8 / 25) (17 / 25) stageSpec3A.envNext 17 ∧
    EnvDeletedSourceEnergy D D_dual F_dual (2 / 5) (173 / 250) stageSpec3B.envNext 33 ∧
    EnvDeletedSourceEnergy D D_dual F_dual (1 / 2) (88 / 125) stageSpec3C.envNext 49 := by
  have hCore1 : EnvCoreColumnEnergy D D_dual F_dual stageSpec3A.d_lo stageSpec3A.r_lo stageSpec3A.envNext 15 := by
    simpa only [(by norm_num : (1 : ℝ) + 14 = 15)] using
      envCoreColumnEnergy_step stageSpec3A stageSpec3A_valid hβ51 D D_dual h2000_eps h2000_e hfine_dual
        emb hemb F_dual (m_prev := 1) (m_prev_core := 1) le_rfl
        (fun h => by simp [stageSpec3A] at h) (fun _ => rfl)
        (fun _ _ hr1 => stageSpec3A_envNext_eq hr1)
        (fun h => by simp [stageSpec3A] at h)
        (fun h => by simp [stageSpec3A] at h)
        (fun h => by simp [stageSpec3A] at h)
  have hDel1 : EnvDeletedSourceEnergy D D_dual F_dual stageSpec3A.d_lo stageSpec3A.r_lo stageSpec3A.envNext 17 := by
    simpa only [(by norm_num : (15 : ℝ) + 2 = 17)] using
      deleted_source_energy_of_envCore D D_dual ht_eq F_dual
        stageSpec3A_valid.d_lo_bounds.1 (by norm_num) stageSpec3A_envValid hCore1
  have hCore2 : EnvCoreColumnEnergy D D_dual F_dual stageSpec3B.d_lo stageSpec3B.r_lo stageSpec3B.envNext 31 := by
    simpa only [(by norm_num : (17 : ℝ) + 14 = 31)] using
      envCoreColumnEnergy_step stageSpec3B stageSpec3B_valid hβ51 D D_dual h2000_eps h2000_e hfine_dual
        emb hemb F_dual (m_prev := 17) (m_prev_core := 15) (by norm_num)
        (fun _ => by norm_num) (fun h => by simp [stageSpec3B] at h)
        stageSpec3B_envNext_lo
        (fun _ => stageSpec3B_envNext_hi)
        (fun _ => hDel1) (fun _ => hCore1)
  have hDel2 : EnvDeletedSourceEnergy D D_dual F_dual stageSpec3B.d_lo stageSpec3B.r_lo stageSpec3B.envNext 33 := by
    simpa only [(by norm_num : (31 : ℝ) + 2 = 33)] using
      deleted_source_energy_of_envCore D D_dual ht_eq F_dual
        stageSpec3B_valid.d_lo_bounds.1 (by norm_num) stageSpec3B_envValid hCore2
  have hCore3 : EnvCoreColumnEnergy D D_dual F_dual stageSpec3C.d_lo stageSpec3C.r_lo stageSpec3C.envNext 47 := by
    simpa only [(by norm_num : (33 : ℝ) + 14 = 47)] using
      envCoreColumnEnergy_step stageSpec3C stageSpec3C_valid hβ51 D D_dual h2000_eps h2000_e hfine_dual
        emb hemb F_dual (m_prev := 33) (m_prev_core := 31) (by norm_num)
        (fun _ => by norm_num) (fun h => by simp [stageSpec3C] at h)
        stageSpec3C_envNext_lo
        (fun _ => stageSpec3C_envNext_hi)
        (fun _ => hDel2) (fun _ => hCore2)
  have hDel3 : EnvDeletedSourceEnergy D D_dual F_dual stageSpec3C.d_lo stageSpec3C.r_lo stageSpec3C.envNext 49 := by
    simpa only [(by norm_num : (47 : ℝ) + 2 = 49)] using
      deleted_source_energy_of_envCore D D_dual ht_eq F_dual
        stageSpec3C_valid.d_lo_bounds.1 (by norm_num) stageSpec3C_envValid hCore3
  exact ⟨hDel1, hDel2, hDel3⟩

/-- Combined Stage-0 (`d' < 1 / 2` via `counts_0`) and 3-stage lever-arm complete-factor
(`1 / 2 ≤ d' ≤ 5 / 6` via `counts_3` at `εm = 50 * D.t`) unconditional source-moment supply
(`SourceMomentsAtStage3`) with a single simultaneous height exponent `τ`. -/
theorem stage3_lever_source_moments_combined
    (hβ51 : (51 / 100 : ℝ) ≤ HeckeZeroSupremum.beta)
    (D D_dual : Parameters.HighData subDelta)
    (ht_eq : D_dual.t = D.t)
    (hfine : ∀ j, D.ell j ≤ detectorMesh subDelta D.t / 200)
    (h2000_eps : 2000 * D_dual.ε ≤ D_dual.t)
    (h2000_e : 2000 * D_dual.e ≤ D_dual.t)
    (hfine_dual : ∀ k, D_dual.ell k ≤ detectorMesh subDelta D_dual.t / 200)
    (emb : Fin D.N ↪ Fin D_dual.N)
    (hemb : ∀ j, D_dual.ell (emb j) = (2 / 3 : ℝ) * D.ell j)
    (F_dual : ProbeFinalAssembly.SourceData D_dual)
    (F : ProbeFinalAssembly.SourceData D)
    (hmod : F.modulus = F_dual.modulus)
    (hW_eq : F.W = F_dual.W)
    (counts_0 : CountParameters F.modulus ⊤ D.t)
    (counts_3 : CountParametersStage3 F.modulus ⊤ (50 * D.t)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < (1 / 200 : ℝ) / 2 ∧ 4 * τ < (1 / 200) * D.cost ∧ τ < D.t ∧
      2 * τ ≤ D.t ∧ τ * (2 + 4 * D.eps) < D.t ∧
      ∀ η : Character, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z' : ℝ in atTop,
        SourceMomentBound F counts_0 η Z' τ (C * Z' ^ D.t) (Z' ^ (2 * τ)) ∧
        ∀ rows : Finset FreeRow, ∀ d' a : ℝ,
          1 / 2 ≤ d' → d' ≤ 5 / 6 → 51 / 100 < a → a ≤ 1 →
          (∀ u ∈ rows, u.val ≠ 1 ∧ Z' ^ (1 / 100 : ℝ) ≤ rowNorm u ∧
            (calibrationForSet F.S F.maximal).residueMonoid u.val ≠ 0 ∧
            rowNorm u ≤ Z' ^ (d' - D.t)) →
          ∀ i : ℕ, ∀ z : ℂ, z.re = 17 / 50 → |z.im| ≤ Z' ^ (2 * τ) →
            SourceMomentsAtStage3 F.modulus ⊤ le_top F.S F.exclusions.prime η rows D.ell
              (fun _ y => (F.w y : ℂ)) Z' d' a D.ε τ (5 / 6) 2 D.t D.t i z subDelta
              (if 2 * a - 1 ≤ 5 / 6 then counts_3.cB else counts_3.cH)
              (if 2 * a - 1 ≤ 5 / 6 then counts_3.kB else counts_3.kH)
              (C * Z' ^ D.t) (Z' ^ (2 * τ)) (50 * D.t) := by
  have hβ_hi : HeckeZeroSupremum.beta ≤ 7 / 8 :=
    HeckeCommonProbe.beta_le_seven_eighths ProbeFinalAssemblyUnconditional.common_probe
  have ht_pos : 0 < D.t := D.t_pos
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
  obtain ⟨J_0, hJ_0, hmom_0⟩ := source_moments F counts_0 mesh hmesh hfine hp hz
  obtain ⟨Jr_B, hraw_B⟩ := ProbeDetectorInverseRawField.fixed_raw_profiles
    counts_3.cB counts_3.kB counts_3.cB_pos counts_3.kB_pos
  obtain ⟨Jr_H, hraw_H⟩ := ProbeDetectorInverseRawField.fixed_raw_profiles
    counts_3.cH counts_3.kH counts_3.cH_pos counts_3.kH_pos
  obtain ⟨Jim, him⟩ := ProbeDetectorInverseMarkedField.source_batch_inverse_marked F.modulus ⊤ le_top F
  obtain ⟨Jm, hm⟩ := ProbeDetectorPlainMarkedFineField.source_batch_plain_marked_fine F mesh hmesh hfine hp
  obtain ⟨Ju, hu⟩ := ProbeDetectorPlainUnmarkedRestrictedField.source_batch_plain_unmarked D F hz
  obtain ⟨hDel1, hDel2, hDel3⟩ :=
    stage3ABC_deleted_source_energy hβ51 D D_dual ht_eq h2000_eps h2000_e hfine_dual emb hemb F_dual
  obtain ⟨τ_d1, J_sel1, hτ_d1_pos, _hτ_d1_le, hsel1_all⟩ :=
    source_batch_selected_inverse_marked_of_envDel D D_dual ht_eq F_dual F hmod hW_eq
      (r_seg_lo := 69 / 100) (r_seg_hi := 457 / 625) (g0 := 8498 / 15625) (g1 := 14 / 25)
      (by norm_num) (by norm_num) le_rfl
      (fun r _ _ => by
        change 8498 / 15625 - (14 / 25) * r ≤ max (stageSpec3A.line r) (stageSpec3A.envPrev r)
        refine le_trans ?_ (le_max_left _ _)
        unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A; linarith only [])
      hDel1
  obtain ⟨τ_d2, J_sel2, hτ_d2_pos, _hτ_d2_le, hsel2_all⟩ :=
    source_batch_selected_inverse_marked_of_envDel D D_dual ht_eq F_dual F hmod hW_eq
      (r_seg_lo := 87 / 125) (r_seg_hi := 181 / 250) (g0 := 2252051 / 4000000) (g1 := 9383 / 16000)
      (by norm_num) (by norm_num) (by norm_num)
      (fun r _ _ => by
        change 2252051 / 4000000 - (9383 / 16000) * r ≤ max (stageSpec3B.line r) (stageSpec3B.envPrev r)
        refine le_trans ?_ (le_max_left _ _)
        unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3B; linarith only [])
      hDel2
  obtain ⟨τ_d3, J_sel3, hτ_d3_pos, _hτ_d3_le, hsel3_all⟩ :=
    source_batch_selected_inverse_marked_of_envDel D D_dual ht_eq F_dual F hmod hW_eq
      (r_seg_lo := 141 / 200) (r_seg_hi := 719 / 1000) (g0 := 11493211 / 20000000) (g1 := 48211 / 80000)
      le_rfl (by norm_num) (by norm_num)
      (fun r _ _ => by
        change 11493211 / 20000000 - (48211 / 80000) * r ≤ max (stageSpec3C.line r) (stageSpec3C.envPrev r)
        refine le_trans ?_ (le_max_left _ _)
        unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3C; linarith only [])
      hDel3
  let τ_dual : ℝ := min τ_d1 (min τ_d2 τ_d3)
  have hτ_dual_pos : 0 < τ_dual := lt_min hτ_d1_pos (lt_min hτ_d2_pos hτ_d3_pos)
  let J_nat : ℕ := Jr_B + Jr_H + Jim + Jm + Ju + J_sel1 + J_sel2 + J_sel3
  let J_big : ℝ := J_0 + (J_nat : ℝ) + 8 / τ_dual + 1
  have hJ_big : 0 ≤ J_big := by dsimp only [J_big]; positivity
  obtain ⟨τ, hτ, hτd, hτcost, hτt, hτJ, hτeps⟩ := D.height_choice J_big hJ_big
  have hτ2 : 2 * τ ≤ D.t := by nlinarith only [hτJ, hτ, hJ_big]
  have hτ1 : τ ≤ 1 := by linarith only [hτt, D.t_small]
  have h2τ_le_dual : 2 * τ ≤ τ_dual / 4 := by
    have h1 : 2 * τ * (8 / τ_dual) ≤ D.t := by
      have hle : 8 / τ_dual ≤ J_big := by
        dsimp only [J_big]; have := Nat.cast_nonneg (α := ℝ) J_nat; linarith only [hJ_0, this]
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * τ)
      linarith only [hm, hτJ, hτ]
    have h2 : 2 * τ * (8 / τ_dual) ≤ 1 := h1.trans (D.t_small.trans (by norm_num))
    have h3 := (div_le_iff₀ hτ_dual_pos).mp (by rwa [← mul_div_assoc] at h2 : (2 * τ * 8) / τ_dual ≤ 1)
    linarith only [h3, hτ_dual_pos]
  refine ⟨τ, hτ, hτd, hτcost, hτt, hτ2, hτeps, ?_⟩
  intro η
  obtain ⟨C₀, hC₀, hb₀_all⟩ := hmom_0 η
  let data_η := sourceMomentData F.modulus ⊤ le_top F.S F.exclusions.prime η
  choose CrB_l hCrB_l hb_rawB using fun l : Label => hraw_B (data_η l)
  choose CrH_l hCrH_l hb_rawH using fun l : Label => hraw_H (data_η l)
  let Cr : ℝ := 1 + (∑ l : Label, CrB_l l) + ∑ l : Label, CrH_l l
  have hCr_pos : 0 < Cr := by
    have h1 := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => (hCrB_l l).le)
    have h2 := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => (hCrH_l l).le)
    dsimp only [Cr]; linarith only [h1, h2]
  have hCrB_le (l : Label) : CrB_l l ≤ Cr := by
    have h1 := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hCrB_l j).le) (Finset.mem_univ l)
    have h2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hCrH_l j).le)
    dsimp only [Cr]; linarith only [h1, h2]
  have hCrH_le (l : Label) : CrH_l l ≤ Cr := by
    have h1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => (hCrB_l j).le)
    have h2 := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => (hCrH_l j).le) (Finset.mem_univ l)
    dsimp only [Cr]; linarith only [h1, h2]
  obtain ⟨Cim, hCim, him_η⟩ := him η
  obtain ⟨Cm, hCm, hm_η⟩ := hm η
  obtain ⟨Cu, hCu, hu_η⟩ := hu η
  obtain ⟨Csel1, hCsel1, hsel1_η⟩ := hsel1_all η
  obtain ⟨Csel2, hCsel2, hsel2_η⟩ := hsel2_all η
  obtain ⟨Csel3, hCsel3, hsel3_η⟩ := hsel3_all η
  let C_sum : ℝ := C₀ + Cr + Cim + Cm + Cu + Csel1 + Csel2 + Csel3
  let C_tot : ℝ := C_sum * (2 : ℝ) ^ J_big
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot, C_sum]; positivity
  refine ⟨C_tot, hCtot_pos, ?_⟩
  filter_upwards [hb₀_all τ hτ hτ1, him_η, hm_η, hu_η, hsel1_η, hsel2_η, hsel3_η,
    (tendsto_rpow_atTop (div_pos hτ_dual_pos (by norm_num : (0 : ℝ) < 4))).eventually
      (eventually_ge_atTop (2 : ℝ))] with Z' hb₀ him_z hm_z hu_z hsel1_z hsel2_z hsel3_z h2_qtr
  have hZ1 : 1 < Z' := him_z.1
  have hZp : 0 < Z' := zero_lt_one.trans hZ1
  have h2τ_J0 : 2 * τ * (1 + J_0) ≤ D.t := by
    have hle : 1 + J_0 ≤ J_big := by
      dsimp only [J_big]; have := Nat.cast_nonneg (α := ℝ) J_nat
      have : 0 ≤ 8 / τ_dual := by positivity
      linarith only [this, ‹0 ≤ (J_nat : ℝ)›]
    nlinarith only [hle, hτJ, hτ]
  have hb₀_abs : SourceMomentBound F counts_0 η Z' τ (C_tot * Z' ^ D.t) (Z' ^ (2 * τ)) := by
    have h1 := polynomial_height_absorption C₀ Z' τ J_0 D.t hC₀.le hZ1.le hτ.le hJ_0
      (by linarith only [h2τ_J0])
    have h2 : C₀ * (2 : ℝ) ^ J_0 ≤ C_tot := by
      dsimp only [C_tot, C_sum]
      exact mul_le_mul (by linarith only [hCr_pos, hCim, hCm, hCu, hCsel1, hCsel2, hCsel3])
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by
          dsimp only [J_big]; have := Nat.cast_nonneg (α := ℝ) J_nat
          have : 0 ≤ 8 / τ_dual := by positivity
          linarith only [this, ‹0 ≤ (J_nat : ℝ)›]))
        (Real.rpow_nonneg zero_le_two _) (by positivity)
    exact hb₀.mono_constant hZp.le (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hZp.le _)))
  refine ⟨hb₀_abs, ?_⟩
  intro rows d' a hd_lo hd_hi _ha _ha1 hrows i z hz_re hz_im
    q B hB_sub hdata hrev _hslots hwidths hprof hupper hext _hmesh _hbin _hfam
    bin label left right hne
  let height : ℝ := Z' ^ (2 * τ)
  have hh0 : 0 ≤ height := Real.rpow_nonneg hZp.le _
  have hh1 : 1 ≤ height := Real.one_le_rpow hZ1.le (by positivity)
  have hpow_nat (K : ℕ) (hK : K ≤ J_nat) :
      (1 + height) ^ K ≤ (2 : ℝ) ^ J_big * Z' ^ D.t := by
    have h2J : 2 * τ * (J_nat : ℝ) ≤ D.t := by
      have hle : (J_nat : ℝ) ≤ J_big := by
        dsimp only [J_big]; have : 0 ≤ 8 / τ_dual := by positivity
        linarith only [hJ_0, this]
      nlinarith only [hle, hτJ, hτ]
    calc (1 + height) ^ K
        ≤ (1 + height) ^ J_nat := pow_le_pow_right₀ (by linarith only [hh0]) hK
      _ ≤ (2 * height) ^ J_nat := pow_le_pow_left₀ (by positivity) (by linarith only [hh1]) J_nat
      _ = (2 : ℝ) ^ (J_nat : ℝ) * Z' ^ (2 * τ * (J_nat : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (Z' ^ (2 * τ)),
            ← Real.rpow_mul hZp.le]
      _ ≤ (2 : ℝ) ^ J_big * Z' ^ D.t :=
          mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by
              dsimp only [J_big]; have : 0 ≤ 8 / τ_dual := by positivity
              linarith only [hJ_0, this]))
            (Real.rpow_le_rpow_of_exponent_le hZ1.le h2J)
            (Real.rpow_nonneg hZp.le _) (Real.rpow_nonneg zero_le_two _)
  have hcoef_le {c : ℝ} {K : ℕ} (_hc0 : 0 ≤ c) (hc : c ≤ C_sum) (hK : K ≤ J_nat) :
      c * (1 + height) ^ K ≤ C_tot * Z' ^ D.t := by
    calc c * (1 + height) ^ K
        ≤ C_sum * ((2 : ℝ) ^ J_big * Z' ^ D.t) :=
          mul_le_mul hc (hpow_nat K hK) (pow_nonneg (by positivity) _)
            (by dsimp only [C_sum]; positivity)
      _ = C_tot * Z' ^ D.t := by dsimp only [C_tot]; ring
  have hd_200 : (1 / 200 : ℝ) ≤ d' := by linarith only [hd_lo]
  have hU1 : 1 < Z' ^ d' := Real.one_lt_rpow hZ1 (by linarith only [hd_lo])
  have hUp : 0 < Z' ^ d' := zero_lt_one.trans hU1
  let F_fib := B.fiber bin label left right hne
  have hfd : F_fib.rowData = data_η label := by change B.data label = data_η label; rw [hdata]
  have hrows_lo : ∀ u ∈ rows, Z' ^ (1 / 100 : ℝ) ≤ rowNorm u := fun u hu => (hrows u hu).2.1
  have him_val := him_z.2 d' hd_200 a D.ε (cutoffStage3 (2 * a - 1) q) (Z' ^ τ)
    ((Z' ^ d') ^ (τ / (2 * (5 / 6)))) i B hdata hprof hupper hwidths
    (fun s => by rw [hext]; exact hz_re) bin label left right hne height hh0
  have hmarked := hm_z.2 rows hrows_lo d' hd_200 a (cutoffStage3 (2 * a - 1) q) (Z' ^ τ)
    ((Z' ^ d') ^ (τ / (2 * (5 / 6)))) i B hB_sub hdata hprof hwidths
    (fun s => by rw [hupper]) (fun s => by rw [hext]; exact hz_re)
    bin label left right hne height hh0 (fun s => by rw [hext]; exact hz_im)
  have hunmarked := hu_z.2 rows hrows_lo d' hd_200 a (cutoffStage3 (2 * a - 1) q) (Z' ^ τ)
    ((Z' ^ d') ^ (τ / (2 * (5 / 6)))) i B hB_sub hdata hprof hwidths
    bin label left right hne height hh0
  have hbase_Dt : Moments F_fib subDelta
      (if 2 * a - 1 ≤ 5 / 6 then counts_3.cB else counts_3.cH)
      (if 2 * a - 1 ≤ 5 / 6 then counts_3.kB else counts_3.kH)
      (C_tot * Z' ^ D.t) height D.t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn σ hσ t ht
      rw [hfd]
      split_ifs with hδ56
      · have hpB := hb_rawB label F_fib.reverse n hn (Z' ^ d') hUp
          (cutoffStage3 (2 * a - 1) q) F_fib.r σ hσ height t hh0 ht
        have hcB : CrB_l label * (1 + height) ^ Jr_B ≤ C_tot * Z' ^ D.t :=
          hcoef_le (hCrB_l label).le
            (by dsimp only [C_sum]; linarith only [hCrB_le label, hC₀, hCim, hCm, hCu, hCsel1, hCsel2, hCsel3])
            (by dsimp only [J_nat]; omega)
        exact ⟨ProbeFinalAssembly.rawMoment_mono_constant hpB.1 hcB,
          ProbeFinalAssembly.rawMoment_mono_constant hpB.2 hcB⟩
      · have hpH := hb_rawH label F_fib.reverse n hn (Z' ^ d') hUp
          (cutoffStage3 (2 * a - 1) q) F_fib.r σ hσ height t hh0 ht
        have hcH : CrH_l label * (1 + height) ^ Jr_H ≤ C_tot * Z' ^ D.t :=
          hcoef_le (hCrH_l label).le
            (by dsimp only [C_sum]; linarith only [hCrH_le label, hC₀, hCim, hCm, hCu, hCsel1, hCsel2, hCsel3])
            (by dsimp only [J_nat]; omega)
        exact ⟨ProbeFinalAssembly.rawMoment_mono_constant hpH.1 hcH,
          ProbeFinalAssembly.rawMoment_mono_constant hpH.2 hcH⟩
    · intro sel hsel hc1 hc2 n hn σ hσ t ht
      exact (him_val sel hsel hc1 hc2 n hn σ hσ t ht).trans
        (mul_le_mul_of_nonneg_right
          (hcoef_le hCim.le (by dsimp only [C_sum]; linarith only [hC₀, hCr_pos, hCm, hCu, hCsel1, hCsel2, hCsel3])
            (by dsimp only [J_nat]; omega))
          (Real.rpow_nonneg hUp.le _))
    · intro sel hsel hc j k hjk σ hσ t ht
      exact (hmarked sel hsel hc j k hjk σ hσ t ht).trans
        (mul_le_mul_of_nonneg_right
          (hcoef_le hCm.le (by dsimp only [C_sum]; linarith only [hC₀, hCr_pos, hCim, hCu, hCsel1, hCsel2, hCsel3])
            (by dsimp only [J_nat]; omega))
          (Real.rpow_nonneg hUp.le _))
    · intro j k hjk σ hσ t ht
      exact (hunmarked j k hjk σ hσ t ht).1.trans
        (mul_le_mul_of_nonneg_right
          (hcoef_le hCu.le (by dsimp only [C_sum]; linarith only [hC₀, hCr_pos, hCim, hCm, hCsel1, hCsel2, hCsel3])
            (by dsimp only [J_nat]; omega))
          (Real.rpow_nonneg hUp.le _))
  have hz_im_dual : |z.im| ≤ (1 / 2 : ℝ) * ((Z' ^ d') ^ (3 / (2 * d'))) ^ τ_dual := by
    have h1 : Z' ^ (2 * τ) ≤ Z' ^ (τ_dual / 4) :=
      Real.rpow_le_rpow_of_exponent_le hZ1.le h2τ_le_dual
    have h2 : 2 * Z' ^ (τ_dual / 4) ≤ Z' ^ τ_dual := by
      have hprod : 2 * Z' ^ (τ_dual / 4) ≤ Z' ^ (τ_dual / 4) * Z' ^ (τ_dual / 4) :=
        mul_le_mul_of_nonneg_right h2_qtr (Real.rpow_nonneg hZp.le _)
      rw [← Real.rpow_add hZp, show τ_dual / 4 + τ_dual / 4 = τ_dual / 2 by ring] at hprod
      exact hprod.trans (Real.rpow_le_rpow_of_exponent_le hZ1.le (by linarith only [hτ_dual_pos]))
    have h3 : Z' ^ τ_dual ≤ ((Z' ^ d') ^ (3 / (2 * d'))) ^ τ_dual := by
      have _h32 : 1 ≤ 3 / (2 * d') := (le_div_iff₀ (by linarith only [hd_lo])).mpr (by linarith only [hd_hi])
      have hZ_le : Z' ≤ (Z' ^ d') ^ (3 / (2 * d')) := by
        rw [← Real.rpow_mul hZp.le, show d' * (3 / (2 * d')) = (3 / 2 : ℝ) by
          field_simp [(by linarith only [hd_lo] : d' ≠ 0)]]
        exact (Real.rpow_one Z').symm.le.trans (Real.rpow_le_rpow_of_exponent_le hZ1.le (by norm_num))
      exact Real.rpow_le_rpow hZp.le hZ_le hτ_dual_pos.le
    linarith only [hz_im, h1, h2, h3]
  have hZd_dual_ge1 : 1 ≤ (Z' ^ d') ^ (3 / (2 * d')) :=
    Real.one_le_rpow hU1.le (div_nonneg (by norm_num) (by linarith only [hd_lo]))
  have hz_im_1 : |z.im| ≤ (1 / 2 : ℝ) * ((Z' ^ d') ^ (3 / (2 * d'))) ^ τ_d1 :=
    hz_im_dual.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZd_dual_ge1 (min_le_left _ _)) (by norm_num))
  have hz_im_2 : |z.im| ≤ (1 / 2 : ℝ) * ((Z' ^ d') ^ (3 / (2 * d'))) ^ τ_d2 :=
    hz_im_dual.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZd_dual_ge1
        ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num))
  have hz_im_3 : |z.im| ≤ (1 / 2 : ℝ) * ((Z' ^ d') ^ (3 / (2 * d'))) ^ τ_d3 :=
    hz_im_dual.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZd_dual_ge1
        ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num))
  refine ⟨moments_mono_eps hU1.le (by positivity) (by linarith only [ht_pos]) hbase_Dt, ?_, ?_, ?_⟩
  · intro hr0 hr1 selected hselected hcap n hn s hs t ht
    have hs_val := hsel1_z.2 d' hd_lo hd_hi a D.ε (cutoffStage3 (2 * a - 1) q) (Z' ^ τ)
      ((Z' ^ d') ^ (τ / (2 * (5 / 6)))) i B hdata hprof hupper hwidths z hz_re hz_im_1 hext
      bin label left right hne height hh0 hr0 hr1 selected hselected hcap n hn s hs t ht
    exact hs_val.trans (mul_le_mul
      (hcoef_le hCsel1.le (by dsimp only [C_sum]; linarith only [hC₀, hCr_pos, hCim, hCm, hCu, hCsel2, hCsel3])
        (by dsimp only [J_nat]; omega))
      (Real.rpow_le_rpow_of_exponent_le hU1.le (by linarith only [ht_pos]))
      (Real.rpow_nonneg hUp.le _) (by positivity))
  · intro hr0 hr1 selected hselected hcap n hn s hs t ht
    have hs_val := hsel2_z.2 d' hd_lo hd_hi a D.ε (cutoffStage3 (2 * a - 1) q) (Z' ^ τ)
      ((Z' ^ d') ^ (τ / (2 * (5 / 6)))) i B hdata hprof hupper hwidths z hz_re hz_im_2 hext
      bin label left right hne height hh0 hr0 hr1 selected hselected hcap n hn s hs t ht
    exact hs_val.trans (mul_le_mul
      (hcoef_le hCsel2.le (by dsimp only [C_sum]; linarith only [hC₀, hCr_pos, hCim, hCm, hCu, hCsel1, hCsel3])
        (by dsimp only [J_nat]; omega))
      (Real.rpow_le_rpow_of_exponent_le hU1.le (by linarith only [ht_pos]))
      (Real.rpow_nonneg hUp.le _) (by positivity))
  · intro hr0 hr1 selected hselected hcap n hn s hs t ht
    have hs_val := hsel3_z.2 d' hd_lo hd_hi a D.ε (cutoffStage3 (2 * a - 1) q) (Z' ^ τ)
      ((Z' ^ d') ^ (τ / (2 * (5 / 6)))) i B hdata hprof hupper hwidths z hz_re hz_im_3 hext
      bin label left right hne height hh0 hr0 hr1 selected hselected hcap n hn s hs t ht
    exact hs_val.trans (mul_le_mul
      (hcoef_le hCsel3.le (by dsimp only [C_sum]; linarith only [hC₀, hCr_pos, hCim, hCm, hCu, hCsel1, hCsel2])
        (by dsimp only [J_nat]; omega))
      (Real.rpow_le_rpow_of_exponent_le hU1.le (by linarith only [ht_pos]))
      (Real.rpow_nonneg hUp.le _) (by positivity))

end Stage3LeverArmDualRowMoments

end GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein

end
